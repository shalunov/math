import B2InsideFinite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem insideDef.graph (h : SharpActualInnerZF V I) (ip : I p)
    (d : insideDef V I p P) (u : I U) (w : I W) (a : ∀ i, I (s i)) :
    ∃ G, I G ∧ V.Rel U W G (fun i j => P (push i (push j s))) := by
  obtain ⟨D,id,t⟩ := h.product u w
  have q : insideDef V I p (fun r => ∃ j, I j ∧ ∃ i, I i ∧ r 0 = V.ordered i j ∧
      P (push i (push j (fun n => r (n+1))))) := by
    apply insideDef.exists
    apply insideDef.exists
    apply insideDef.both
    · apply insideDef.ordered h
    obtain ⟨φ,b⟩ := d
    let ρ := push 0 (push 1 (push 2 (fun n => n+4)))
    refine ⟨sharpRename ρ φ,fun r c => ?_⟩
    rw [sharp_class_rename]
    let r' := push (r 0) (push (r 1) (fun n => r (n+3)))
    have eq : push p r ∘ ρ = push p r' := by
      funext n; rcases n with _|_|_|n <;> rfl
    rw [eq]
    exact b r' (inner_push (inner_push (fun n => c (n+3)) (c 1)) (c 0))
  obtain ⟨G,ig,e⟩ := q.cut h ip id a
  refine ⟨G,ig,fun z m => (t _).mp ((e _).mp m).1,?_⟩
  intro i j m n
  constructor
  · intro v
    obtain ⟨_,j',_,i',_,b,l⟩ := (e _).mp v
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (x := i) (y := j) b
    exact l
  intro v
  exact (e _).mpr ⟨(t _).mpr ⟨_,_,m,n,rfl⟩,_,h.transitive _ _ w n,_,h.transitive _ _ u m,rfl,v⟩

theorem SharpActualInnerZF.padded (h : SharpActualInnerZF V I) (u : I U)
    {n : V.obj} (hn : V.mem n V.omega) (mf : V.Map f V.omega U) :
    ∃ b, I b ∧ V.Map b V.omega U ∧ sharpAssignmentAgree V n f b := by
  obtain ⟨r,t,b⟩ := sharp_assignment_prefix mf hn
  have ir := h.finiteDomain u hn t
  let x := V.app f V.empty
  have m : V.mem x U := (mf.2 _ V.laws.infinity.1.1).1
  have d : insideDef V I r (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬V.mem (s 0) (s 2) ∧ s 1 = s 4)) := by
    repeat first | apply insideDef.either | apply insideDef.both | apply insideDef.mem | apply insideDef.neg | apply insideDef.eq | apply insideDef.pair h
  obtain ⟨G,ig,z⟩ := d.graph (s := push n (push r (V.env x))) h ir h.actual_omega.1 u
    (inner_push (inner_push (fun _ => h.transitive _ _ u m) ir) (h.transitive _ _ h.actual_omega.1 hn))
  change V.Rel V.omega U G (fun i y => (V.mem i n ∧ V.atPair r i y) ∨ (¬V.mem i n ∧ y = x)) at z
  obtain ⟨mg,v⟩ := z.map (by
    intro i _
    by_cases e : V.mem i n
    · refine ⟨_,(t.2 _ e).1,.inl ⟨e,(t.2 _ e).2⟩,?_⟩
      rintro y _ (⟨_,p⟩|⟨a,_⟩)
      · exact (map_at t p).symm
      exact (a e).elim
    exact ⟨_,m,.inr ⟨e,rfl⟩,fun _ _ q => q.elim (fun j => (e j.1).elim) And.right⟩)
  refine ⟨G,ig,mg,?_⟩
  intro i y l
  have iw := V.omega_ord.1 _ hn _ l
  have eq := map_at t ((v i iw).elim And.right (fun k => (k.1 l).elim))
  refine (b i y l).trans ?_
  exact ⟨fun c => ((map_at t c).symm.trans eq).symm ▸ (mg.2 _ iw).2,
    fun c => (eq.trans (map_at mg c)) ▸ (t.2 _ l).2⟩

end IU13B2.Dyadic.InternalTree.Loom
