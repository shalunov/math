import CohenInternal.Rivals
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

theorem common_price (p : Op M) (B : Real M) (f : Inside a) (j u m : N M) :
    ∃ d, ∀ i, i < m → (∀ n, n ≤ d → Cheap p j (a i) u (Cyl B n) n) →
      ∀ n, Cheap p j (a i) u (Cyl B n) n := by
  let F := fun i n => ¬Cheap p j (a i) u (Cyl B n) n
  have d : SeqDef M F := by
    intro Γ C I J i n
    have v := (cheapPC p (kon j) ident.left (kon u) ident.right.left ident.right.right).localPred
      (((FnV.fixed f).call i).cp ((cylD (RV.const B) n).cp n))
    simp only [lo_cp,hi_cp] at v
    exact v.neg
  have g : Inside (fun i => minim (F i)) :=
    graph_exists (minD (P:=fun z => F (asN M z))
      (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨z,v⟩ := finite_bound g m
  refine ⟨z,fun i l h n => ?_⟩
  apply byContradiction;intro t
  exact (min_spec (SeqDef.row d i) ⟨n,t⟩).1 (h _ (v _ l))

def mixRate (n j u : N M) := rate (plus (reserve j u) (three M)) (accuracy n)
def requestError (n h : N M) := plus (S (accuracy n)) (requests (accuracy n) h)

/-- Bound simultaneous selection of the target bin and failure of the
deadline guard. The final test's forward oracle B may be arbitrary. -/
theorem bin_price (b : Thin (Follows p B Z k) (reserve j u))
    (r : h = mixRate n j u) (d : LocalPred M D₀)
    (q : ∀ s, D₀ s → (canon (slots k) (pow h)).get s (Cyl Z k) = 0 ∧
      ¬∀ v, Cheap p j ((mixSeries h).table (cp k s)) u (Cyl B v) v) :
    Rare ((mixSeries h).tickets k) (plus (three M) (requestError n h)) D₀ := by
  let g := canon (slots k) (pow h)
  let m := (mixSeries h).tickets k
  let t := fun s => (mixSeries h).table (cp k s)
  have a : Inside t := graph_exists ((FnV.fixed (mixSeries h).tableIn).call
    ((Num.const _).cp (Num.norm (V.root M))))
  obtain ⟨v,y⟩ := common_price p B a j u m
  let w := Cyl Z 0
  have e : lo w = 0 := lo_tab _ _
  apply clopen_markov (w:=w) (t:=reserve j u) d (rivalD p B Z g v)
    (rivalL _ _ _ _ _) _ (by rw [e];exact zle _)
  · intro s l f x
    rw [e,zp] at x
    obtain ⟨o,g₀⟩ := q s f
    exact g₀ (y _ l (fun _ z => cheap_from_rivals (mixSeries_spec h k s) o b x z))
  · intro R
    have t : plus (reserve j u) (plus (three M) (requestError n h)) = plus h h := by
      rw [←add_assoc,r,requestError]
      exact rate_eq _ _
    rw [t]
    exact rival_high _ _ _ _ _ _
  intro _ R _
  exact (own Z 0).transfer (by rw [e];exact fun _ v => (lt0 _ v).elim)

end CohenWords.Internal
