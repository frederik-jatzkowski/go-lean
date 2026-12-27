//go:build ignore

package main

import (
	"log"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
)

func main() {
	if err := loadedgo.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
