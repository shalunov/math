import FirstJump.Internal.Estimates.Envelope

/-! Reindex the single Coding grid by the pair of prefix indices.
Only finite-range injectivity is needed. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing (segment_card)
variable {B U K : N M} {f : Fn M} {F J : N M → N M → N M}

structure Address (B U K : N M) (J : N M → N M → N M) : Prop where
  defn : Matrix J
  bound : ∀ i j, i < B → j < U → J i j < K
  inj : ∀ i j k l, i < B → j < U → k < B → l < U → J i j = J k l → i = k ∧ j = l

def graph (F : N M → N M → N M) (B : N M) (j : N M) :=
  pile B (fun i v => v < F i j)

theorem graphD (h : Matrix F) (B : N M) : SeqDef M (graph F B) := by
  intro Γ A I J i j
  unfold graph pile
  apply D.exN
  apply D.exN
  let s := Num.norm (V.last A)
  let t := Num.norm (V.last A.up)
  exact (s.up.lt (Num.const _)).and ((t.lt (h s.up i.up.up)).and (j.up.up.eq (s.up.cp t)))

theorem graph_card (h : Matrix F) (B U : N M) :
    Card (pile U (graph F B)) (norm₁ B U F) := by
  have h' : Matrix (fun i j => F j i) := h.flip
  apply pile_card (graphD h _) (h'.total B)
  intro j _
  exact pile_card (fun i v => v.lt (h i (Num.const _))) (h'.row j)
    (fun _ _ => segment_card _)

theorem Address.bound_sum (h : Address B U K J) (w : Inside f) :
    norm₁ B U (fun i j => f (J i j)) ≤ sigma K f := by
  have u : Matrix (fun i j => f (J i j)) := fun i j => (FnV.fixed w).call (h.defn i j)
  let t := fun x => cp (J (lo (hi x)) (lo x)) (hi (hi x))
  have v : Inside t := by
    let i := Num.norm (V.root M)
    exact graph_exists ((h.defn i.hi.lo i.lo).cp i.hi.hi)
  have a : Card (pile K (fun i z => z < f i)) (sigma K f) :=
    pile_card (fun i z => z.lt ((FnV.fixed w).call i)) w (fun _ _ => segment_card _)
  apply (graph_card u B U).le a v
  · rintro _ ⟨j,_,q,⟨i,z,p,l,rfl⟩,rfl⟩
    exact ⟨J i j,z,h.bound _ _ p q,l,by simp only [t,lo_cp,hi_cp]⟩
  rintro _ _ ⟨j,_,q,⟨i,z,p,_,rfl⟩,rfl⟩ ⟨j',_,q',⟨i',z',p',_,rfl⟩,rfl⟩ e
  simp only [t,lo_cp,hi_cp] at e
  obtain ⟨f,rfl⟩ := cp_inj e
  obtain ⟨rfl,rfl⟩ := h.inj _ _ _ _ p q p' q' f
  rfl

theorem norm₁_scale (h : Matrix F) (B U k : N M) :
    norm₁ B U (fun i j => stretch (F i j) k) = stretch (norm₁ B U F) k := by
  have h' : Matrix (fun i j => F j i) := h.flip
  unfold norm₁
  rw [←sigma_stretch (h'.total B)]
  exact congrArg (sigma U) (funext fun j => sigma_stretch (h'.row j) B k)

end FirstJump.Internal.Estimates
