import RN223Lifts
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {p q e L R K T : M.obj}

def PairWith (M : Model.{u}) (I a Y W L R K T q e : M.obj) :=
  ∀ b, Typical M I (fun r => M.mem (pairOut M I a Y W r) b) ↔
    Typical M M.omega (fun t =>
      M.mem (M.ordered (Raw M R (copy M L q 0 t)) (Raw M T (copy M K e 1 t))) b)

theorem pair_substitute (sec : Sections M) (y : OneOutput M I Y) (w : OneOutput M I W)
    (l : Matches M I a Y L R) (k : Matches M I a W K T)
    (hp : Emb M I p) (hq : Emb M L q) (he : Emb M K e) (b : M.obj) :
    Typical M M.omega (fun t => M.mem (pairCopy M I a Y W p t) b) ↔
    Typical M M.omega (fun t =>
      M.mem (M.ordered (Raw M R (copy M L q 0 t)) (Raw M T (copy M K e 1 t))) b) := by
  refine Iff.trans (substitute sec y l hp hq 0
    (fun t z => M.mem (M.ordered z (Output M I a W (copy M I p 1 t))) b)
    (by intro r; unfold Output; cp223)
    (by intro r; unfold Output; cp223)
    (by intro r; unfold Output Raw; cp223)
    (by unfold Output; cp223)
    (by unfold Output Raw; cp223)
    (by intro U h r t z; rw [copy_outside h nz])) ?_
  exact substitute sec w k hp he 1
    (fun t z => M.mem (M.ordered (Raw M R (copy M L q 0 t)) z) b)
    (by intro r; unfold Raw; cp223)
    (by intro r; unfold Output Raw; cp223)
    (by intro r; unfold Raw; cp223)
    (by unfold Output Raw; cp223)
    (by unfold Raw; cp223)
    (by intro U h r t z; rw [copy_outside h (Ne.symm nz)])

/-- Each representative may use its own countable fair source. -/
theorem pair_with_iff (ad : AD M) (sec : Sections M) (c : CountableIn M I)
    (y : OneOutput M I Y) (w : OneOutput M I W)
    (sy : Reads M I F a Y) (sw : Reads M I G a W)
    (l : Matches M I a Y L R) (k : Matches M I a W K T)
    (hq : Emb M L q) (he : Emb M K e) :
    PairWith M I a Y W L R K T q e ↔ Disjoint M F G := by
  apply Iff.trans _ (pair_iff ad sec c y w sy sw)
  constructor
  · exact fun h _ hp b => (h b).trans (pair_substitute sec y w l k hp hq he b).symm
  · obtain ⟨p,hp⟩ := c
    exact fun h b => (h p hp b).trans (pair_substitute sec y w l k hp hq he b)

end IU223FO
