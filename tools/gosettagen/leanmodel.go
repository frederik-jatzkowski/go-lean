//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
)

func main() {
	if err := leanmodel.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
