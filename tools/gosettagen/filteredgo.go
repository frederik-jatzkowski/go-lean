//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
)

func main() {
	if err := filteredgo.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
