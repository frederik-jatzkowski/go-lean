//go:build ignore

package main

import (
	"context"
	"log"
	"os"

	"github.com/frederik-jatzkowski/go-lean/internal/enums"
)

// Regenerate compiler enums while the full CLI's generated drivers are stale.
func main() {
	if len(os.Args) != 2 {
		log.Fatal("expected a package path")
	}
	if err := enums.Process(context.Background(), ".", os.Args[1], true); err != nil {
		log.Fatal(err)
	}
}
