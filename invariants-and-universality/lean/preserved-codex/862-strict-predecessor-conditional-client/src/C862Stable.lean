import C862Slice

/-! Cofinal stable degrees contain a full Martin cone. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Client
open IU862.Native.Bridge IU862.Native.Iteration IU881.Freeze
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem stable_invariant {f : M.obj} {x y : Real M} (e : degree x = degree y)
    (a : StableAt f x) : StableAt f y := by
  obtain ⟨u,v⟩ := (degree_eq x y).mp e
  apply a.mono
  intro r h
  have t : degree (join x r) = degree (join y r) :=
    (degree_eq _ _).mpr ⟨join_le (u.trans (join_l _ _)) (join_r _ _),
      join_le (v.trans (join_l _ _)) (join_r _ _)⟩
  unfold obs at h ⊢
  rwa [← t,← e]

def StableDegree (M : Model.{u}) (f d : M.obj) :=
  ∃ x : Real M, d = degree x ∧ StableAt f x

theorem stable_definable (f : M.obj) : D (base M) (StableDegree M f) := by
  apply D.exR
  let x := RV.view (V.last (base M))
  apply D.and ((V.root M).up.eq (V.degree x))
  apply IU881.fairD
  intro Δ B l y h v
  exact (obsV f (r:=fun t => view M (l t).2) (x.v.pull h) v).eq
    (((V.const f).rd (V.degree x)).pull h)

theorem stable_cone {L f : M.obj} (ad : AD M) (nf : ¬ failureCode M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (g : Maps M (Deg M) (Deg M) f)
    (b : Real M)
    (miss : ∀ y, TLe b y → ¬ Below M (degree y) (read M f (degree y))) :
    ∃ c : Real M, ∀ x, TLe c x → StableAt f x := by
  have d := stable_definable f
  have full : Big M L (StableDegree M f) := by
    apply (l.decide d).resolve_right
    intro h
    obtain ⟨a,t⟩ := (cone_big l m d.neg).mp h
    obtain ⟨_,_,e⟩ := constant_on_slice ad nf g (join b a)
      (fun y h => miss y ((join_l _ _).trans h))
    obtain ⟨r,k⟩ := IU881.Freeze.realize (stable_extensions ad e)
    exact t (join (join b a) r) ((join_r _ _).trans (join_l _ _)) ⟨_,rfl,k⟩
  obtain ⟨c,h⟩ := (cone_big l m d).mp full
  refine ⟨c,fun x hx => ?_⟩
  obtain ⟨y,e,a⟩ := h x hx
  exact stable_invariant e.symm a

theorem strict_stable {L W f : M.obj} (ad : AD M) (nf : ¬ failureCode M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (s : Strict M (Deg M) L (Deg M) W)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f) :
    ∃ c : Real M, ∀ x, TLe c x → StableAt f x := by
  obtain ⟨_,b,h⟩ := strict_misses l m s g p
  exact stable_cone ad nf l m g b (fun y e => (h y e).2)

end IU862.Client
end
