import IU323Image
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

variable {o : Bool}
theorem imageSizes {e f y : M.obj} (h : Into M (Xhat M) (X M) (read M e))
    (p : Alternatives M (fiber M o n e f y)) : Alternatives M (copyFiber M o n e f y) := by
  have l := fiberLevel M o n e f y
  apply transport (vlift o n e (V.root M)) _ _ p
  · intro z
    rw [copyFiber_spec h]
    constructor
    · rintro ⟨v,hv,k,rfl⟩
      exact ⟨pack M o v,(l _).mpr ⟨_,hv,k,rfl⟩,lift_pack o e v⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨v,hv,k,rfl⟩ := (l _).mp hx
      exact ⟨v,hv,k,(lift_pack o e v).symm⟩
  · intro x z hx hz eq
    obtain ⟨v,hv,_,rfl⟩ := (l _).mp hx
    obtain ⟨w,hw,_,rfl⟩ := (l _).mp hz
    let back := fun u => pick M.empty (fun a => M.mem a (Xhat M) ∧ read M e a = u)
    have rev (r : Fin n → M.obj) (hr : Point M r) : back ∘ (read M e ∘ r) = r := by
      funext i
      have k := memHat.mpr (hr.1 i)
      exact pick_spec (p:=fun a => M.mem a (Xhat M) ∧ read M e a = read M e (r i))
        ⟨k,rfl⟩ (fun a ha => h.2 a _ ha.1 k ha.2)
    simp only [lift_pack] at eq
    have u := mapPack back eq
    rwa [rev v hv,rev w hw] at u

/-- The pointwise condition is imposed only on the actual internal real carrier. -/
def matchReal (M : Model.{u}) (G : CE.System T) {m : Nat} (t u : T)
    (s : Fin n → M.obj) (r : Fin m → M.obj) :=
  ∃ σ : (G.M (shape M t s)).Iso (G.M (shape M u r)), G.allow σ ∧
    ∀ x : IU823FO.Real M, (G.M _).q (col M u r x.v) = σ.e ((G.M _).q (col M t s x.v))

theorem offC {x : M.obj} (h : Point M s) (d : ¬ M.mem x (C M)) (t : T) :
    col M t s x = zeroCol (shape M t s) := by
  apply Subtype.ext
  apply Set.ext; intro i
  exact ⟨fun e => (d ((h.1 i).1 _ e)).elim,fun e => e.elim⟩

theorem realCondition {m : Nat} {r : Fin m → M.obj} {u : T} (hs : Point M s) (hr : Point M r) :
    matchReal M G t u s r ↔ Relation M G t u s r := by
  constructor
  · rintro ⟨σ,h,k⟩
    refine ⟨σ,h,fun x => ?_⟩
    by_cases d : M.mem x (C M)
    · exact k ⟨x,(M.power_spec _ _).mp d⟩
    · rw [offC hs d,offC hr d]
      exact (G.M _).map_bot.trans ((congrArg σ.e (G.M _).map_bot).trans σ.bot).symm
  · exact fun ⟨σ,h,k⟩ => ⟨σ,h,fun x => k x.v⟩

/-- The same earlier copy, all mixed comparisons, and the actual domain and graph
of each map. No constraint on how many inputs give a particular answer. -/
structure Canonized (M : Model.{u}) (G : CE.System T) (e : M.obj)
    (arity : T → Nat) (ordered : T → Bool) (maps : T → M.obj) (Y : M.obj) : Prop where
  pos : ∀ t, 0 < arity t
  copyGraph : GraphOn M (Xhat M) (read M e) e
  copyInto : Into M (Xhat M) (X M) (read M e)
  preserves : ∀ t : T, ∀ k : Nat, ∀ s : Fin k → M.obj, (∀ i, Small M (s i)) →
    shape M t (read M e ∘ s) = shape M t s
  mapGraph : ∀ t, GraphOn M (tuples M (ordered t) (arity t) (X M))
    (read M (maps t)) (maps t)
  target : ∀ t z, M.mem z (tuples M (ordered t) (arity t) (X M)) →
    M.mem (read M (maps t) z) Y
  classifies : ∀ t u, ∀ s : Fin (arity t) → M.obj, ∀ r : Fin (arity u) → M.obj,
    Point M s → Point M r →
    (ans M (ordered t) e (maps t) s = ans M (ordered u) e (maps u) r ↔ matchReal M G t u s r)

theorem intersections (G : CE.System T) (t : T) (s : Fin n → M.obj) (v : (G.M (shape M t s)).Q) :
    ∃ d : (shape M t s).E, ∀ x, v ⊓ (G.M _).q (col M t s x) = v ↔ ∀ i ∈ d.val, M.mem x (s i) := by
  obtain ⟨d,h⟩ := CE.principal_preimage (G.M _).q (G.M _).onto (G.M _).map_inf v
  exact ⟨d,fun x => (h (col M t s x)).trans
    ⟨fun k _ hi => k hi,fun k _ hi => k _ hi⟩⟩

/-- Corollary 3.2.3, the cardinal argument on the one previously canonized
copy. The first set is the pullback, the second the literal fiber on the image. -/
theorem fiberSizes {e Y : M.obj} {arity : T → Nat} {ordered : T → Bool} {maps : T → M.obj}
    (h : Canonized M G e arity ordered maps Y) (t : T) (y : M.obj) :
    Alternatives M (fiber M (ordered t) (arity t) e (maps t) y) ∧
    Alternatives M (copyFiber M (ordered t) (arity t) e (maps t) y) := by
  have k : Rule M G t (fun s : Fin (arity t) → M.obj => ans M (ordered t) e (maps t) s = y) := by
    intro s r hs hr p
    exact Iff.trans ⟨fun q => p.trans q.symm,fun q => q.symm.trans p⟩
      ((h.classifies t t s r hs hr).trans (realCondition hs hr))
  have a := levelSizes (fiberLevel M _ _ e _ y) k
  exact ⟨a,imageSizes h.copyInto a⟩

end IU323
