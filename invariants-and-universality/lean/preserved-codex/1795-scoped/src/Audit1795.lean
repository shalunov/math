import Printed1795
import Tagged1795

/-! Separate import client and expanded audit of all definitions at the endpoint. -/
open IU179
set_option pp.funBinderTypes true
#print WeightAtMost
#print HasInvBase
#print Omits
#print PrimeGuest
#print BanachGuest
#print OneGuest
#print FaceNumbers
#print SystemNumbers
#print FaceLower
#print MissingFaces
#check hostTables
#check oneGuestOfMissingFaces
#check oneGuestOmitted
#check oneGuestOfSystemNumbers
#check oneGuestJump
#check oneGuestTransfer
#print axioms IU179.hostTables
#print axioms IU179.oneGuestOfMissingFaces
#print axioms IU179.oneGuestOmitted
#print axioms IU179.oneGuestOfSystemNumbers
#print axioms IU179.oneGuestJump
#print axioms IU179.oneGuestTransfer
#check IU179.printedOfFaceNumbers
#print axioms IU179.printedOfFaceNumbers
#print IU179.TaggedOmission
#check IU179.oneGuestOfTaggedOmission
#print axioms IU179.oneGuestOfTaggedOmission
