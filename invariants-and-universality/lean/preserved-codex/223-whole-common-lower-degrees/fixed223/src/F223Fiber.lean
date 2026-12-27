import F223Least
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
variable {P R : Real M → Prop}

def Fiber (W : Real M) (G : M.obj) (y r : Real M) :=
  ¬OpenAt W 0 r ∧ Root G r = y

def First (W : Real M) (G : M.obj) (r : Real M) :=
  LexMin (Fiber W G (Root G r)) r

theorem fiberD {a r : Γ → Real M} (W : Real M) (G : M.obj) (u : RV A a) (t : RV A r) :
    D A (fun i => Fiber W G (a i) (r i)) :=
  (openR W 0 t).neg.and (sameD (rootD G t) u)

theorem firstD (W : Real M) (G : M.obj) : Region M (First W G) := by
  intro Γ A r t
  apply D.and (fiberD W G (rootD G t) t)
  apply D.allN; apply D.allN
  let n := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  apply (i.lt n.up).imp
  apply allR
  let s := RV.view (V.last A.up.up)
  exact (fiberD W G (rootD G t.up.up.up) s).imp ((agreeD t.up.up.up s i.up).imp
    (((bitD s i.up).eq (Num.const _)).imp ((bitD t.up.up.up i.up).eq (Num.const _))))

theorem first_unique (p : First E₀ G x) (q : First E₀ G y) (e : Root G x = Root G y) :
    x = y := by
  unfold First at p
  rw [e] at p
  exact lex_unique p q

theorem first_exists {W : Real M} (v : ∀ i b, StableOn W (fun r => bit (Root G r) i = b))
    (p : ¬OpenAt W 0 r₀) : ∃ s, First W G s ∧ Root G s = Root G r₀ := by
  let P := Fiber W G (Root G r₀)
  have d : Region M P := fun t => fiberD W G (RV.const _) t
  have h (r) (u : ∀ n, ∃ s, P s ∧ Agree r s n) : P r := by
    have q : ¬OpenAt W 0 r := by
      intro o
      obtain ⟨n,e⟩ := openO _ _ _ o
      obtain ⟨s,g,t⟩ := u n
      exact g.1 (e _ t)
    refine ⟨q,Real.by_bit (fun i => ?_)⟩
    obtain ⟨n,a⟩ := v i _ r q rfl
    obtain ⟨s,g,t⟩ := u n
    exact (a s g.1 t).symm.trans (congrArg (fun z => bit z i) g.2)
  obtain ⟨s,a⟩ := compact_leader d ⟨r₀,p,rfl⟩ h
  have z := a.1.2
  refine ⟨s,?_,z⟩
  unfold First; rw [z]; exact a

/-- A pair of original finite program indices. The first computes
the output representative of an input in the compact piece. The
second uses the definable least preimage and a fixed extra parameter. -/
def Via (W : Real M) (G : M.obj) (z y : Real M) (c : N M) (r : Real M) :=
  ∃ s, First W G s ∧ Recognizes y (Root G s) (lo c) ∧ Recognizes (join z s) r (hi c)

theorem viaD (W : Real M) (G : M.obj) (z : Real M) : RelationD M (Via W G z) := by
  intro Γ A r s i a c b
  apply D.exR
  let y := RV.view (V.last A)
  exact (firstD W G y).and ((recognizesD a.up (rootD G y) c.up.lo).and
    (recognizesD ((RV.const z).join y) b.up c.up.hi))

theorem via_unique {W : Real M} (p : Via W G z₀ y c r₀) (q : Via W G z₀ y c r₁) :
    r₀ = r₁ := by
  obtain ⟨r,h,a,b⟩ := p
  obtain ⟨s,g,u,v⟩ := q
  obtain rfl := first_unique h g (recognizes_unique a u)
  exact recognizes_unique b v

end IU223FO.Fixed
