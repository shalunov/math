import IU8101PMonotone
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {E F G X Dm C R I : M.obj}

theorem generated_union (e : Generated M E) (f : Generated M F) : Generated M (TapeUnion M E F) := by
  have t : Generated M (IU882.C M) := generated_clopen
    ⟨fun _ h => h,0,fun x y _ => iff_of_true ((IU882.C_spec _).mpr ⟨x,rfl⟩) ((IU882.C_spec _).mpr ⟨y,rfl⟩)⟩
  have q : TapeUnion M E F =
      ClopenDiff M (IU882.C M) (ClopenDiff M (ClopenDiff M (IU882.C M) E) F) := by
    apply M.ext
    intro z
    rw [tapeUnion_spec,clopenDiff_spec,clopenDiff_spec,clopenDiff_spec]
    have a := native_event e.1 z
    have b := native_event f.1 z
    tauto
  rw [q]
  exact generated_diff t (generated_diff (generated_diff t e) f)

theorem generated_all (e : Native M E) : Generated M E := by
  have z : Generated M M.empty := generated_clopen
    ⟨fun _ h => (M.empty_spec _ h).elim,0,fun _ _ _ => iff_of_false (M.empty_spec _) (M.empty_spec _)⟩
  refine by_cylinders (P:=Generated M) (fun v => generatedD v) z
    (fun n x => generated_clopen (tapeCylinder_clopen n x)) (fun _ _ _ _ _ => generated_diff) ?_ E e
  intro H g _ b
  let P := fun i : N M => Generated M (PrefixUnion M H i)
  have d : D (base M) (fun x => P (asN M x)) :=
    generatedD (vPrefixUnion (V.const H) (Num.norm (V.root M)))
  have y : P 0 := by unfold P;rw [prefixUnion_zero];exact z
  have s (i : N M) (ih : P i) : P (S i) := by
    have q := M.ext _ _ fun x => (prefixUnion_succ H i (native_event (g.2 _ i.ok)) x).trans
      (tapeUnion_spec _ _ _).symm
    unfold P
    rw [q]
    exact generated_union ih (b i)
  let K := tab M M.omega fun x => PrefixUnion M H (asN M x)
  have r (i : N M) : read M K i.v = PrefixUnion M H i := by
    unfold K
    rw [(tab_spec _ (vPrefixUnion (V.const H) (Num.norm (V.root M)))).2 _ i.ok,asN_v]
  apply generated_limit (G:=K) (fun i => by rw [r]; exact D.ind (r:=P) d y s i)
    ((actualBorel_sigma M).2.2.2 _ g)
  left
  constructor
  · intro i j l
    rw [r,r];exact prefixUnion_chain _ l
  intro x
  rw [roster_joins g]
  simp only [r,prefixUnion_spec]
  exact ⟨fun ⟨i,u⟩ => ⟨S i,native_event (g.2 _ i.ok) _ u,i,ltS.mpr (Or.inl rfl),u⟩,
    fun ⟨_,_,i,_,u⟩ => ⟨i,u⟩⟩

theorem by_clopen {P : M.obj → Prop} (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (d : ∀ {Δ : Type u} {W : Ctx M Δ} {g : Δ → M.obj}, V W g → D W (fun t => P (g t)))
    (cl : ∀ U, InternallyClopen M U → P (back M (Part M X I) (pack M Dm C I) U))
    (lim : ∀ H Y, (∀ i : N M, Event (piChart M X Dm I) (read M H i.v)) →
      Event (piChart M X Dm I) Y → ChainLimit M H Y → (∀ i : N M, P (read M H i.v)) → P Y)
    (e : Event (piChart M X Dm I) E) : P E := by
  obtain ⟨U,u,rfl⟩ := pi_generated p a e
  let W := Part M X I
  let f := pack M Dm C I
  have v : Internal M f := (pi_stream p I).defn
  refine (generated_all u).induct (P:=fun Y => P (back M W f Y)) (fun t => d (backV v W t)) cl ?_
  intro G Y b y l
  let H := tab M M.omega fun i => back M W f (read M G i)
  have r (i : N M) : read M H i.v = back M W f (read M G i.v) :=
    (tab_spec _ (backV v W ((V.const G).rd (V.root M)))).2 _ i.ok
  exact lim H _ (fun i => by rw [r];exact stream_native (pi_stream p _) (b i).1)
    (stream_native (pi_stream p _) y) (l.imp (back_up v r) (back_down v r))
    (fun i => by rw [r];exact (b i).2)

end IU8101.FO.Probability
