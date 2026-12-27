//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/selection"
)

func main() {
	if err := selection.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
