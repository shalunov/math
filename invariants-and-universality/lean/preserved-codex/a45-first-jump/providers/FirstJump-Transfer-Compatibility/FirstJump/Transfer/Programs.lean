import FirstJump.Transfer.Presentations

/-! Realize the literal pair of programs for any selected degree
representative. The same tape and both levels of programs are retained. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {x y z m : Real M} {F : Real M → M.obj}

/-- A representative change precomposes only the first program.
The second program still uses the fixed jump of the input. -/
theorem change_oracle (h : TLe y z) (t : Minima.Internal.CommonTest x y) :
    Minima.Internal.CommonTest x z := by
  obtain ⟨r,e,l,V,W,⟨f,d,g⟩,u,v,b⟩ := t
  exact ⟨r,e,l,V,W,⟨f,Computes.trans h d,g⟩,u,v,b⟩

theorem transfer_programs (d : TLe x y) (t : Minima.Internal.CommonTest x y)
    (r : Minima.Internal.RandomMinimum x m) : FirstJump.Internal.BothPrograms x y m := by
  obtain ⟨V,W,⟨a,c,e⟩,⟨b,f,g⟩,u,h⟩ := transfer d t r
  exact ⟨a,b,V,W,c,e,f,g,u,h⟩

theorem at_programs (d : FirstJump.Internal.Above F x)
    (t : Minima.Internal.At F Minima.Internal.CommonTest x)
    (h : F x = degree y) (r : Minima.Internal.RandomMinimum x m) :
    FirstJump.Internal.BothPrograms x y m := by
  obtain ⟨z,b,l⟩ := d
  obtain ⟨a,c,q⟩ := t
  exact transfer_programs (l.trans ((degree_eq z y).mp (b.symm.trans h)).1)
    (change_oracle ((degree_eq a y).mp (c.symm.trans h)).1 q) r

end FirstJump.Transfer.Internal
