//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
)

func main() {
	if err := corego.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
