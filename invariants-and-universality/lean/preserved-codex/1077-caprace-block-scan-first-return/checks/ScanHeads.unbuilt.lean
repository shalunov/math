import IU1077WireReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.blockNext
#print Pattern.onRim
#print Pattern.localNext
#check @Pattern.blockNext_face
#check @Pattern.blockNext_border
#check @Pattern.blockNext_border_wrap
#check @Pattern.blockNext_border_singleton
#check @Pattern.local_val
#check @Pattern.local_bounds
#check @Pattern.local_layout
#check @Pattern.local_rim_pos
#check @Pattern.local_rim_port
#check @Pattern.local_mates
#check @Pattern.local_stem_ports
#check @Pattern.site_free
#check @Pattern.site_injective
#check @Pattern.sigma_triangle
#check @Pattern.sigma_exterior
#check @Pattern.pre_sigma
#check @Pattern.wire_before_after
#check @Pattern.wire_address_iff
#check @Pattern.pair_orientation
#check @Pattern.wire_prefix
#check @Pattern.wire_ends
#check @Pattern.rho_apply
#check @Function.iterate_succ_apply'
#check @Equiv.Perm.coe_pow
