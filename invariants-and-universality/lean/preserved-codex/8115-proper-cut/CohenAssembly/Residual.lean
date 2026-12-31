import CohenAssembly.Candidate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def residual (T : Real M → Prop) :=
  ∃ D, Dense D ∧ ∀ G, AllOpen D G → T G

variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}

theorem residual.map (p : residual T₀) (q : ∀ x, T₀ x → Q₀ x) : residual Q₀ := by
  obtain ⟨D,d,g⟩ := p
  exact ⟨D,d,fun x u => q x (g x u)⟩

theorem residual.and (p : residual T₀) (q : residual Q₀) :
    residual (fun x => T₀ x ∧ Q₀ x) := by
  obtain ⟨U,h,a⟩ := p
  obtain ⟨W,l,b⟩ := q
  let Z (i : N M) := if lo i = 0 then U else W
  have d : ChoiceDef M (fun i => OpenAt (Z i) (hi i)) := by
    intro Γ C I X i x
    apply D.congr (p:=fun t => (lo (I t) = 0 ∧ OpenAt U (hi (I t)) (X t)) ∨
      (¬lo (I t) = 0 ∧ OpenAt W (hi (I t)) (X t)))
    · have r := i.lo.eq (Num.const 0)
      exact (r.and (openD (RV.const _) i.hi x)).or (r.neg.and (openD (RV.const _) i.hi x))
    intro t
    by_cases g : lo (I t) = 0 <;> simp [Z,g]
  obtain ⟨D,r⟩ := open_code d (fun _ => openO _ _)
  refine ⟨D,?_,?_⟩
  · intro i w
    have g : Dense (Z i) := by unfold Z;split <;> assumption
    obtain ⟨x,u,y⟩ := g (hi i) w
    exact ⟨x,u,(r _ _).mpr y⟩
  intro x t
  exact ⟨a x (fun i => by simpa only [Z,lo_cp,hi_cp,ite_true] using (r _ _).mp (t (cp 0 i))),
    b x (fun i => by simpa only [Z,lo_cp,hi_cp,ite_eq_right nz] using (r _ _).mp (t (cp 1 i)))⟩

theorem residual_all (ad : AD M) (d : ChoiceDef M F) (p : ∀ i, residual (F i)) :
    residual (fun G => ∀ i, F i G) := by
  let R (i : N M) (U : Real M) := Dense U ∧ ∀ G, AllOpen U G → F i G
  have u : ChoiceDef M R := by
    intro Γ C I X i x
    apply D.and (denseD x)
    apply D.allR
    let g := RV.view (IU823FO.V.last C)
    exact (allOpenD x.up g).imp (d i.up g)
  obtain ⟨H,h⟩ := real_choice ad u p
  let Z (i : N M) := entry M H (lo i)
  have w : ChoiceDef M (fun i => OpenAt (Z i) (hi i)) :=
    fun i x => openD (entryD (IU823FO.V.const _) i.lo) i.hi x
  obtain ⟨D,r⟩ := open_code w (fun _ => openO _ _)
  refine ⟨D,?_,fun x t i => (h i).2 x (fun j => ?_)⟩
  · intro i v
    obtain ⟨x,z,b⟩ := (h (lo i)).1 (hi i) v
    exact ⟨x,z,(r _ _).mpr b⟩
  simpa only [Z,lo_cp,hi_cp] using (r _ _).mp (t (cp i j))

theorem regular_all (d : ChoiceDef M F) (u : ∀ i, Overt (F i)) :
    residual (fun x => ∀ i, regular (F i) x) := regular_code d u

theorem regular_rows (e d a : N M) (B : Real M) (c : N M) :
    residual (fun x => ∀ l w m i, regular (row e d a B c l w m i) x) := by
  let R (z : N M) := row e d a B c (lo z) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z)))
  have r : ChoiceDef M R := fun i x =>
    rowD _ _ _ _ _ i.lo i.hi.lo i.hi.hi.lo i.hi.hi.hi x
  apply (regular_all r (fun _ => row_open _ _ _ _ _ _ _ _ _)).map
  intro x v l w m i
  simpa only [R,lo_cp,hi_cp] using v (cp l (cp w (cp m i)))

theorem regular_holes (e d a : N M) (B : Real M) (c : N M) :
    residual (fun x => ∀ l w m, regular (hole e d a B c l w m) x) := by
  let R (z : N M) := hole e d a B c (lo z) (lo (hi z)) (hi (hi z))
  have r : ChoiceDef M R := fun i x => holeD _ _ _ _ _ i.lo i.hi.lo i.hi.hi x
  apply (regular_all r (fun _ => hole_open _ _ _ _ _ _ _ _)).map
  intro x v l w m
  simpa only [R,lo_cp,hi_cp] using v (cp l (cp w m))

end CohenAssembly
