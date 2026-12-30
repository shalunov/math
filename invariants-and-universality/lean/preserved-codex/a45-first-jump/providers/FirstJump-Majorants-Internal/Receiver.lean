import FirstJump.Majorants.InternalCoding

open IU16410 IU823FO IU821FO
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2

noncomputable section
namespace FirstJump.Majorants.Receiver
universe u
variable {M : Model.{u}} {E : Real M} {lev row : Fn M}
variable {G : Real M → Fn M} {baseTape : Real M → Real M}

example (ad : AD M) (e : Inside lev) (t : OpenTrim E lev) :
    (∃ L, Presents L E lev) ∧ IsClosed (Family E lev) ∧
    (∀ b, ∃ g, Family E lev b g) ∧ (∀ b g, Family E lev b g → Conclusion E lev b g) :=
  major_open ad e t

example (ad : AD M) (e : Inside lev) (t : Trim E lev) (b : Real M) :
    ∃ g, Family E lev b g ∧ Conclusion E lev b g := by
  obtain ⟨_,_,sections,valid⟩ := major ad e t
  obtain ⟨g,v⟩ := sections b
  exact ⟨g,v,valid b g v⟩

example (ad : AD M) (gdef : L2.Graph G) (cont : L2.Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Family E lev (baseTape x) (G x)) :
    FirstJump.Coding.Internal.Majorant (grid G row) :=
  grid_majorant ad gdef cont r idx s

example (ad : AD M) (gdef : L2.Graph G) (cont : L2.Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Family E lev (baseTape x) (G x)) :
    ∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (FirstJump.Coding.Internal.v (FirstJump.Coding.Internal.plan (grid G row)) x R) =
        IU823FO.degree (join x R) :=
  (FirstJump.Coding.Internal.coding (grid_majorant ad gdef cont r idx s)).2.1

#check @major
#check @major_open
#check @familyD
#check @above_open
#check @fixed_m_thin
#check @bound_above
#check @grid_majorant
#check @FirstJump.Coding.Internal.coding
end FirstJump.Majorants.Receiver
