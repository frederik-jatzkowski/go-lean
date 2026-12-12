package e2e

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"
)

func nativeOracle(t *testing.T, source, entry string, inputs []int64) []int64 {
	t.Helper()
	dir := t.TempDir()
	input := filepath.Join(dir, "oracle.c")
	executable := filepath.Join(dir, "oracle")
	if runtime.GOOS == "windows" {
		executable += ".exe"
	}
	var harness strings.Builder
	harness.WriteString(source)
	harness.WriteString("\n#include <stdio.h>\nint main(void) {\n")
	for _, value := range inputs {
		fmt.Fprintf(&harness, "  printf(\"%%lld\\n\", %s(%dLL));\n", entry, value)
	}
	harness.WriteString("  return 0;\n}\n")
	if err := os.WriteFile(input, []byte(harness.String()), 0o600); err != nil {
		t.Fatal(err)
	}
	compileNative(t, dir, input, executable)
	output, err := exec.Command(executable).CombinedOutput()
	if err != nil {
		t.Fatalf("run native C oracle: %v\n%s", err, output)
	}
	fields := strings.Fields(string(output))
	if len(fields) != len(inputs) {
		t.Fatalf("native C oracle returned %d results for %d inputs: %s", len(fields), len(inputs), output)
	}
	results := make([]int64, len(fields))
	for i, field := range fields {
		results[i], err = strconv.ParseInt(field, 10, 64)
		if err != nil {
			t.Fatalf("native C oracle result %q: %v", field, err)
		}
	}
	return results
}

func compileNative(t *testing.T, dir, input, executable string) {
	t.Helper()
	for _, name := range []string{"cc", "clang", "gcc"} {
		if compiler, err := exec.LookPath(name); err == nil {
			runCompile(t, dir, compiler, "-std=c11", "-O2", input, "-o", executable)
			return
		}
	}
	if runtime.GOOS == "windows" {
		if compiler, err := exec.LookPath("cl.exe"); err == nil && os.Getenv("INCLUDE") != "" {
			runCompile(t, dir, compiler, "/nologo", "/TC", "/O2", input, "/Fe:"+executable)
			return
		}
		vswhere := filepath.Join(os.Getenv("ProgramFiles(x86)"), "Microsoft Visual Studio", "Installer", "vswhere.exe")
		output, err := exec.Command(vswhere, "-latest", "-products", "*", "-requires",
			"Microsoft.VisualStudio.Component.VC.Tools.x86.x64", "-property", "installationPath").Output()
		if err == nil && strings.TrimSpace(string(output)) != "" {
			init := filepath.Join(strings.TrimSpace(string(output)), "VC", "Auxiliary", "Build", "vcvars64.bat")
			script := fmt.Sprintf("@call \"%s\" >nul || exit /b 1\r\n@cl /nologo /TC /O2 oracle.c /Fe:oracle.exe\r\n", init)
			if err := os.WriteFile(filepath.Join(dir, "compile.cmd"), []byte(script), 0o600); err != nil {
				t.Fatal(err)
			}
			runCompile(t, dir, "cmd.exe", "/d", "/c", "compile.cmd")
			return
		}
	}
	t.Fatal("native C differential tests require cc, clang, gcc, or Microsoft Visual C++")
}

func runCompile(t *testing.T, dir, executable string, args ...string) {
	t.Helper()
	command := exec.Command(executable, args...)
	command.Dir = dir
	if output, err := command.CombinedOutput(); err != nil {
		t.Fatalf("compile native C oracle: %v\n%s", err, output)
	}
}
