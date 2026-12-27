import IU1077LocalBankReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.LocalJoin
#print Pattern.LocalVertex
#print Pattern.localEquiv
#check @Pattern.local_bank_readback
#check @Pattern.local_bank_ranks
#check @Pattern.local_triangle_edge
#check @Pattern.local_range
#print Pattern.Splice
#print Pattern.Joint
#print Pattern.joint
#check @Pattern.joint_offset
#check @Pattern.joint_stem
#check @Pattern.joint_represent
#check @Pattern.face_sequence
#check @Pattern.exterior_sequence
#check @Pattern.border_val
#check @Pattern.border_size
#print Pattern.onExterior
#print Pattern.onRim
#check @Pattern.orbit_corner
#check @Pattern.orbit_image
#check @Pattern.empty_contour_orbits
#check @Fin.val_rev
#check @Fin.rev_rev
