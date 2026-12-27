//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/normalize"
)

func main() {
	if err := normalize.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
