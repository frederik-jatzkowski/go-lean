//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/dependencycheck"
)

func main() {
	if err := dependencycheck.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
