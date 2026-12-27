import IU1077RotationReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence
open IU1077.Cap.Development.Incidence.Sewing
#print MarkedFace.contour
#print Pattern.Along
#print Pattern.cyclicNext
#check @Pattern.block_size
#check @Pattern.front_val
#check @Pattern.rear_val
#check @Pattern.rim_val
#check @Pattern.bank_some
#check @Pattern.bank_none
#check @Pattern.bank_partial
#check @Pattern.BankStep.reverses
#check @Pattern.in_block
#check @Pattern.full_offset
#check @Pattern.site_read
#check @Pattern.rotation_readback
#check @Quot.eqvGen_exact
#check @Quot.eqvGen_sound
