import F223Propagation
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

/-- The single domain is produced before asking any of the queries.
The additional good event needs only a thin cover of its complement. -/
theorem limit_root {P : Real M → Prop} (ad : AD M) (t : Indices M τ)
    (e : ∀ n, Thin (Error G τ B m Q b₀ n) l) (k : S (S 1) ≤ l)
    (p : Thin (fun r => ¬P r) l) :
    ∃ r, P r ∧ ∀ n, Answer G τ B m Q b₀ r n := by
  obtain ⟨Z,w,a⟩ := relax p k
  let F := fun n r => ¬Error G τ B m Q b₀ n r ∧ ¬OpenAt Z (S (S 1)) r
  have d : ChoiceDef M F := fun i r =>
    (errorD G t B m Q (RV.const _) i r).neg.and (openR Z _ r).neg
  have dec : AntitoneR F := by
    intro i j h r g
    exact ⟨not_not.mpr (fun z b => not_not.mp g.1 z (tll b h)),g.2⟩
  suffices ∃ r, ∀ n, F n r by
    obtain ⟨r,u⟩ := this
    exact ⟨r,byContradiction (fun h => (u 0).2 (a r h)),fun i => not_not.mp (u (S i)).1 i (next i)⟩
  apply byContradiction
  intro bad
  obtain ⟨i,h⟩ := shrink_to_empty ad d dec (fun r g => bad ⟨r,g⟩) (S 1)
  have v : Thin (OpenAt Z (S (S 1))) (S (S 1)) := ⟨Z,w,fun _ => id⟩
  obtain ⟨E,b,g⟩ := (((relax (e i) k).either v).either h)
  obtain ⟨r,q⟩ := full_escape b
  apply q
  apply g
  by_cases y : Error G τ B m Q b₀ i r
  · exact .inl (.inl y)
  by_cases u : OpenAt Z (S (S 1)) r
  · exact .inl (.inr u)
  exact .inr ⟨y,u⟩

theorem recover_payload {r : Real M}
    (h : ∀ n, Answer G τ B m Q (payload x) r n) (s u : N M) :
    TLe x (join (record (IU222FO.Decode.value G r) 0 s)
      (record (IU222FO.Decode.value G (addBits r (payload x))) 0 u)) := by
  apply recursive_readout (B:=B) (m:=m) (Q:=Q)
    (x:=rep G r 0) (T:=τ 0 r) (y:=rep G (addBits r (payload x)) 0)
    (U:=τ 0 (addBits r (payload x)))
  · exact (join_l _ _).trans (join_l _ _)
  · exact (join_l _ _).trans (join_r _ _)
  intro n
  have z := h n
  rw [Answer,target,(payload_rows x n 0).1] at z
  exact z

theorem recognized_mask {r : Real M} (o : Obstruction x 1 G C₀ E₀)
    (a : Edge x E₀ r (addBits r (payload x))) (h : ∀ n, Answer G τ B m Q (payload x) r n)
    (s u : N M) : ∃ c, Recognizes (pairOracle G 1 r (addBits r (payload x)) 0 s u) x c := by
  have z := (matching o a (next _)).1
  rw [pairOracle,(ltS.mp z).resolve_right (lt0 _)]
  exact (tLe_iff_certificates _ _).mp (recover_payload h s u)

/-- The remaining analytic inputs are the actual eventual predictor
and the expansion estimate. Search, propagation, the infinite union,
and the resulting positive-domain contradiction are proved here. -/
theorem defeat (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (a : Eventual G 1)
    (f : Signals M σ) (s : Shifts x m σ) (h : Cross m Q)
    (k : S (S 1) ≤ l) (ex : Expands m Q σ l) : False := by
  obtain ⟨T,D,t,d,g⟩ := a
  let P := fun r => Edge x E₀ r (addBits r (payload x)) ∧ MaskFailure G x (payload x) 1 r
  obtain ⟨B,b⟩ := two_root_tables ad o t d g f (symmetries s) (S (S l))
  let U := ticket G T D
  have e : Thin (fun r => ¬Verified x E₀ G 1 m σ U B r) (S (S l)) :=
    b.sub (fun _ y z => y z.2.2.1)
  have p : Thin (fun r => ¬P r) l := relax
    (b.sub (Q:=fun r => ¬P r) (fun _ y z => y ⟨z.1,z.2.1⟩))
      (ll (.inr (next _)) (.inr (next _)))
  have u : Indices M U := ticketD G t d
  obtain ⟨r,⟨e',n⟩,v⟩ := limit_root ad u
    (fun j => all_depths h s u ex e j _ (flat_payload x)) k p
  obtain ⟨c,w⟩ := recognized_mask o e' v 0 0
  exact n _ (next _) 0 0 c w

end IU223FO.Fixed
