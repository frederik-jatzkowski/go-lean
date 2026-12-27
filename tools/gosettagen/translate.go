//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/translate"
)

func main() {
	if err := translate.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
