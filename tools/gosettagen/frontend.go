//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend"
)

func main() {
	if err := frontend.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
