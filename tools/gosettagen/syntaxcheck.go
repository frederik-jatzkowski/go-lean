//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck"
)

func main() {
	if err := syntaxcheck.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
