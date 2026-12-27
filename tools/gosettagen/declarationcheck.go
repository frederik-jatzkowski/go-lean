//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/declarationcheck"
)

func main() {
	if err := declarationcheck.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
