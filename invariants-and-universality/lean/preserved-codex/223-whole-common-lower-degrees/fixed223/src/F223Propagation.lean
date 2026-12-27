import F223Masks
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}

/-- Loss of every sufficient coalition. -/
def Split (m Q : N M) (σ : N M → Real M → Real M) (P : Real M → Prop) (r : Real M) :=
  ¬∃ q, q < lo Q ∧ ∀ a, a < m → Seat Q q a → ¬P (σ a r)

def Expands (m Q : N M) (σ : N M → Real M → Real M) (k : N M) :=
  ∀ P, Region M P → Thin P k → Thin (Split m Q σ P) (S k)

theorem propagate {b' : Real M} (h : Cross m Q) (e : ∀ j, target b' j = target b₀ (S j))
    (f : ∀ a, a < m → ∀ r, σ a (addBits r b₀) = addBits (σ a r) b')
    (u : Verified x E₀ G 1 m σ τ B r₀) (v : Verified x E₀ G 1 m σ τ B (addBits r₀ b₀))
    (l : Error G τ B m Q b₀ (S n) r₀) :
    Split m Q σ (Error G τ B m Q b' n) r₀ := by
  rintro ⟨q,hq,d⟩
  apply l
  intro i g
  rcases casesN i with rfl | ⟨j,rfl⟩
  · have w := first_bit B m Q (rep G r₀ 0) (τ 0 r₀)
      (rep G (addBits r₀ b₀) 0) (τ 0 (addBits r₀ b₀))
    rw [(u.2 _ (next _)).1,(v.2 _ (next _)).1,leading] at w
    exact w
  have hj : j < n := tll (next _) (ltS.mp g)
  apply vote_step h hq
  intro a ha s
  have z := not_not.mp (d a ha s) j hj
  unfold Answer at z
  rw [← f a ha r₀,e] at z
  exact ⟨_,_,_,_,genuine u ha,genuine v ha,z⟩

theorem estimateD {i : Γ → N M} (G : M.obj) (d : Indices M τ) (B m Q k : N M)
    (h : Num A i) :
    D A (fun a => ∀ b, Flat b → Thin (Error G τ B m Q b (i a)) k) := by
  apply allR
  let b := RV.view (V.last A)
  apply (flatD b).imp
  apply thinD (Num.const _)
  exact errorD G d B m Q b.up.up h.up.up.up (RV.view (V.last A.up.up))

/-- One bank, one bound for all internal depths, including nonstandard
ones. The masks are quantified inside the induction predicate. -/
theorem all_depths (h : Cross m Q) (s : Shifts x m σ) (t : Indices M τ)
    (ex : Expands m Q σ l)
    (u : Thin (fun r => ¬ Verified x E₀ G 1 m σ τ B r) (S (S l))) (n : N M) :
    ∀ b, Flat b → Thin (Error G τ B m Q b n) l := by
  apply D.ind (r:=fun j => ∀ b, Flat b → Thin (Error G τ B m Q b j) l)
    (estimateD G t B m Q l (Num.norm (V.root M))) _ _ n
  · intro b _
    apply (relax u (ll (.inr (next _)) (.inr (next _)))).sub
    exact fun _ e => (e (fun j g => (lt0 j g).elim)).elim
  intro j ih b h'
  obtain ⟨b',hb,e,f⟩ := transport_mask s h'
  have d : Region M (Error G τ B m Q b' j) :=
    fun r => errorD G t B m Q (RV.const _) (Num.const _) r
  have p := ex _ d (ih b' hb)
  apply ((u.either (translate_thin u b)).either p).sub
  intro r k
  by_cases a : Verified x E₀ G 1 m σ τ B r
  · by_cases z : Verified x E₀ G 1 m σ τ B (addBits r b)
    · exact .inr (propagate h e f a z k)
    exact .inl (.inr z)
  exact .inl (.inl a)

end IU223FO.Fixed
