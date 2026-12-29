import RR.ModelCubeDefense
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Listing.Lottery
variable {U W E R : Real M} {L : Fn M} {G : Real M → Real M}

def firstLevel (M : Model.{u}) := S (S (S (eighth M)))

/-- The positive event can be restricted to the name domain at one
additional binary level. This uses only the original recovery relation. -/
theorem restrict_expensive (s : Small E) {D : Real M} (t : Small D)
    (v : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers G R x) n) :
    ∃ H, (∀ x, ¬AllOpen H x → ¬AllOpen D x) ∧ (∀ x, ¬AllOpen H x → ¬AllOpen E x) ∧
      ¬Thin (fun x => ¬AllOpen H x ∧ Recovers G R x) (S n) := by
  obtain ⟨H,h,a,b⟩ := small_union t s
  refine ⟨H,a,b,fun u => v ?_⟩
  have d : Thin (AllOpen H) (S n) := ⟨H,h _,fun _ z => z _⟩
  exact (d.either u).sub (fun _ r => or_iff_not_imp_left.mpr (fun y => ⟨y,r.2⟩))

theorem represented_missing (v : FixedPoint (lawMap baseTape o) g)
    (b : law baseTape U = record g) (s : Assembly.Represented baseTape W U R E G)
    (t : Small E)
    (d : ∀ x, ¬AllOpen E x → TLe (name (law baseTape U) (reader M) x) (G x) ∧
      ∀ r, TLe r (G x) → ¬MartinLof (name (law baseTape U) (reader M) x) r)
    (p : Computes (Null M) L) :
    ∃ f V, Brackets f ∧ Cube f ∧ Below (record f) R ∧ Below R (record f) ∧
      Defended o (record g) f L V ∧
      ∃ n H, firstLevel M ≤ n ∧ ∀ h, H ≤ h →
        Missing (record g) f L V (firstLevel M) n h := by
  obtain ⟨a,_,_,f,w,c,_,z,r,q,i,_⟩ := s
  obtain ⟨D,h,y⟩ := law_names baseTape U
  obtain ⟨H,h₀,h₁,k⟩ := restrict_expensive t h a.2.1
  rw [b] at q i
  obtain ⟨p₀,J,T,V,h₂,h₃,h₄,defense⟩ := priced_rounding v w c z i q p b
  have bad : ¬∃ x r, ¬AllOpen H x ∧ TLe r (G x) ∧ MartinLof (name (law baseTape U) (reader M) x) r :=
    fun ⟨x,r,m,l,o⟩ => (d x (h₁ _ m)).2 r l o
  obtain ⟨n,m,j,k⟩ := counts_tail y h h₀ (fun x u => (d x (h₁ _ u)).1) k bad
    w.inside h₂ h₃ h₄
  rw [b] at k
  exact ⟨f,V,w,c,z,r,defense,n,m,j,fun _ t => missing w.inside (k _ t)⟩

def listLength (m : N M) := S (cp m (pow (mesh m)))

theorem lengthPC (M : Model.{u}) : Computes (Null M) (listLength (M:=M)) :=
  (ident.pair (shiftPC (kon 1) (ident.add ident.succ).succ.succ)).succ

theorem listed_index (s : a < pow (mesh m)) : cp m a < listLength m :=
  ltS.mpr (cpMono (refl _) (.inr s))

end RR.Internal.Cubical
