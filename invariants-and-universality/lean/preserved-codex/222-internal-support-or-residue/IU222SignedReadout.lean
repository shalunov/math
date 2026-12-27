import IU222ObstructionCore

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine
variable {G : M.obj} {x C E : Real M} {n m : N M}
  {T : N M → Real M → N M} {D₀ : N M → N M → Real M → N M → N M}
  {F : N M → Real M → Real M}

def Symmetries (x : Real M) (m : N M) (F : N M → Real M → Real M) :=
  ∀ a, a < m → ∃ f g b, Computes (bit x) f ∧ Computes (bit x) g ∧
    (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) ∧ TLe b x ∧ ∀ r, F a r = Action f b r

def Verified (x E : Real M) (G : M.obj) (n m : N M) (F : N M → Real M → Real M)
    (U : N M → Real M → N M) (B : N M) (r : Real M) :=
  GoodAt G E r (value G r) ∧ ∀ i, i < n → lo (U i r) = bit r 0 ∧
    ∀ a, a < m →
    let s := F a r
    let j := mate G n r s i
    let q := command B i a (U i r)
    let c := dispatch (rep G r i) q
    Edge x E r s ∧ j < n ∧ degree (rep G r i) = degree (rep G s j) ∧
      lo (lo c) = j ∧ hi (lo c) = U j s ∧
      ∀ k v, (∃ w, Query (rep G r i) (cp q (cp k (cp v w)))) ↔ v = bit (rep G s j) k

theorem verified_at (o : Obstruction x n G C E) (f : Symmetries x m F)
    {r : Real M} {B : N M}
    (h : Orbit x (Residue (Revealed G n T D₀) G x E n) r)
    (p : Revealed G n T D₀ r)
    (v : ¬TableMiss x E G n m F (received G (ticket G T D₀)) (ticket G T D₀)
      (Revealed G n T D₀) B r) :
    Verified x E G n m F (ticket G T D₀) B r := by
  refine ⟨good_value o.borel (orbit_self h).1,fun i l => ⟨lo_cp _ _,fun a j => ?_⟩⟩
  obtain ⟨u,z,b,c,d,g,y,t,e⟩ := f a j
  have edge : Edge x E r (F a r) := by
    rw [e]; exact (orbit_edge h c d g y t).1
  have w := matching o edge l
  exact ⟨edge,w.1,w.2,dispatch_exact o v l j p edge⟩

/-- If the labels are eventually predicted, the actual finite table can
be used at both roots simultaneously, with one dyadic budget for every
generator, parent label, and bit query. The shift system is arbitrary
subject to the stated internal signed permutation conditions. -/
theorem two_root_tables (ad : AD M) (o : Obstruction x n G C E)
    (t : Indices M T) (d : PredictorD M D₀) (a : AE M (Revealed G n T D₀))
    (f : Signals M F) (sys : Symmetries x m F) (k : N M) :
    ∃ B, Thin (fun r => ¬ (
      Edge x E r (addBits r (payload x)) ∧ MaskFailure G x (payload x) n r ∧
      Verified x E G n m F (ticket G T D₀) B r ∧
      Verified x E G n m F (ticket G T D₀) B (addBits r (payload x)))) k := by
  let P := Revealed G n T D₀
  have p : Region M P := revealedD G n t d
  let j := S (S k)
  obtain ⟨B,b⟩ := revealed_tables ad x E G n f t d m j
  let V := Verified x E G n m F (ticket G T D₀) B
  let R := Orbit x (Residue P G x E n)
  have u : Thin (fun r => ¬ R r) (S j) := by
    obtain ⟨U,c,e⟩ := (coded_core ad o p).2
    exact ⟨U,c _,fun r h => (not_not.mp (fun q => h (e r q)) : AllOpen U r) _⟩
  have q : Thin (fun r => ¬P r) (S j) := (raw_law ad p).mp a _
  have e : Thin (fun r => ¬ (R r ∧ V r)) (S k) := by
    apply ((u.either q).either b).sub
    intro r z
    by_cases l : R r
    · by_cases g : P r
      · exact .inr (byContradiction (fun v => z ⟨l,verified_at o sys l g v⟩))
      exact .inl (.inr g)
    exact .inl (.inl l)
  refine ⟨B,(e.either (translate_thin e (payload x))).sub ?_⟩
  intro r h
  by_cases l : R r ∧ V r
  · obtain ⟨edge,_,mask⟩ := payload_edge l.1
    exact .inr (fun y => h ⟨edge,mask,l.2,y.2⟩)
  exact .inl l

/-- A precise remaining analytic target on these observations. -/
def Eventual (G : M.obj) (n : N M) :=
  ∃ T D₀, Indices M T ∧ PredictorD M D₀ ∧ AE M (Revealed G n T D₀)

end IU222FO.Decode
