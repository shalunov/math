import D8111Boards
import RelativeZFC824
set_option autoImplicit false
set_option warningAsError true
#check IU16410.Sets
#check IU16410.Formula
#check IU823FO.Model.toSets
#check IU823FO.Model.separation
#check Brief824.ZF.separation
#check Brief824.ZF.application
#check Brief824.ZF.map_via_cells
#check Brief824.Relative.real_inner_zfc
#check Brief824.Relative.model
#check Brief824.Relative.parameter
#check Brief824.Relative.embedding
#check Brief824.Inner.omega
#check Brief824.Relative.inner_zf
#check IU8111DC.Inclusion.mk
#check IU8111DC.Inclusion.inner_game
#check IU8111DC.Inclusion.read_eq
#check IU8111DC.Inclusion.cp_eq
#check IU8111DC.simultaneous_boards
#check IU821FO.entry
#check IU823FO.pick_spec
#check IU823FO.V.rd
#check IU823FO.V.pick
#check IU823FO.V.eq
#check IU823FO.V.const
#check IU823FO.Num.cp
#check IU8111DC.exact_seq
#check IU8111.Chart.part_spec
#check IU821FO.bit_one
#check fun (M : IU823FO.Model) => Brief824.ZF (M.toSets : IU16410.Sets)
#check fun (M : IU823FO.Model) (h : Brief824.ZF M.toSets)
  (f : IU16410.Formula) (s : Nat → M.obj) (a : M.obj) =>
  And.intro (h.separation f s a) (M.separation f s a)
