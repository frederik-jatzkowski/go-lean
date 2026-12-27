//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/backend/lowerlean"
)

func main() {
	if err := lowerlean.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
