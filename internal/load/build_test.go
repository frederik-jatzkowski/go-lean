package load

import (
	"go/types"
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type futureType struct{}

func (t futureType) Underlying() types.Type { return t }
func (futureType) String() string           { return "future-type" }

func TestUnrecognizedTypeRetainsUseSite(t *testing.T) {
	entry := readType(futureType{}, nil, func(types.Object) supportedgo.ObjectID { return 0 })
	program := filtermodel.Program{Types: lean.ArrayFromSlice([]filtermodel.Type{{}, entry})}
	pos := "sample.go:4:13"
	issue := program.ClassifyType(1, 64, pos).Diagnostic
	if issue.Code != filtermodel.UnsupportedGoType || issue.Pos != pos ||
		!strings.Contains(issue.Detail, "future-type") || !strings.Contains(issue.Detail, "futureType") {
		t.Fatalf("unexpected type diagnostic: %+v", issue)
	}
}
