import internal.core.middle.corego.corego

namespace GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego»

@[simp] theorem Let.«continuation_size:Body» (node : Let) :
    sizeOf node.«field:Body» < 1 + sizeOf node := by
  have h := Let.«field_size:Body» node
  omega

@[simp] theorem Branch.«continuation_size:Then» (node : Branch) :
    sizeOf node.«field:Then» < 1 + sizeOf node := by
  have h := Branch.«field_size:Then» node
  omega

@[simp] theorem Branch.«continuation_size:Else» (node : Branch) :
    sizeOf node.«field:Else» < 1 + sizeOf node := by
  have h := Branch.«field_size:Else» node
  omega

@[simp] theorem Match.«continuation_size:Arms» (node : Match) :
    sizeOf node.«field:Arms» < 1 + sizeOf node := by
  have h := Match.«field_size:Arms» node
  omega

@[simp] theorem Arm.«continuation_size:Body» (node : Arm) :
    sizeOf node.«field:Body» < 1 + sizeOf node := by
  have h := Arm.«field_size:Body» node
  omega

@[simp] theorem Arm.«continuation_size:Next» (node : Arm) :
    sizeOf node.«field:Next» < 1 + sizeOf node := by
  have h := Arm.«field_size:Next» node
  omega

end GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego»
