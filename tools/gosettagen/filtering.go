//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filtering"
)

func main() {
	if err := filtering.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
