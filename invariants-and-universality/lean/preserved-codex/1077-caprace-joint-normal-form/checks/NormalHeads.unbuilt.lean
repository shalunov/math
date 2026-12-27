import IU1077JointCoverReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Raw.Join
#print Raw.Position
#print Raw.pos
#check @Raw.descend
#check @Raw.descend_corner
#print Pattern.Splice
#print Pattern.LocalJoin
#print Pattern.JointRep
#print Pattern.readJoint
#print Pattern.Stroke
#check @Pattern.local_joint_readback
#check @Pattern.exterior_joint_readback
#check @Pattern.joint_representatives
#check @Pattern.joint_exterior_read
#check @Pattern.joint_before_offset
#check @Pattern.joint_after_offset
#check @Pattern.local_disjoint
#check @Pattern.local_before_border
#check @Quot.eqvGen_exact
#check @Quot.eqvGen_sound
