import IU883Search
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {X : Event M} {U : Family M} {L R : M.obj}

def chooseRow (X : Event M) (U : Family M) (b : Real M) (x : Real M) :=
  if success X x then U (index X x) x else b

theorem row_rv (h : Borel X) (d : Chart (first X) U) (b' : Real M) (v : RV A a) :
    RV A (fun t => chooseRow X U b' (a t)) := by
  unfold RV chooseRow
  simp only [apply_ite Real.v]
  exact V.ite (h.success.definable (Num.const 0) v)
    (d.defn (index_num h v) v).v (V.const _)

def BitCode (f : Real M → Real M) : Prop := Borel (fun i x => M.mem i.v (f x).v)

theorem row_bits (h : Borel X) (d : Chart (first X) U) (b' : Real M) :
    BitCode (chooseRow X U b') := by
  have b0 : Borel (fun (i : N M) _ => M.mem i.v b'.v) := by
    apply Borel.basic
    · intro Δ B j z l' _; exact l'.v.mem (V.const _)
    · exact fun _ _ t => ⟨0,fun _ _ => t⟩
  have b1 := (d.right.bits h.first.right (f:=lo) (Num.norm (V.root M)).lo).any
  apply (b1.or (h.success.neg.and b0)).congr
  intro i x
  simp only [hi_cp,lo_cp,chooseRow]
  constructor
  · rintro (⟨n,e,k⟩|⟨t,k⟩)
    · rwa [ite_eq_left (show success X x from ⟨n,e.1⟩),index_eq e]
    · rwa [ite_eq_right t]
  · intro k
    split at k
    · exact Or.inl ⟨_,index_first h (by assumption),k⟩
    · exact Or.inr ⟨by assumption,k⟩

def leftLabel (L R : M.obj) (u : Real M) :=
  chooseRow (Candidate L R) (fun i x => leftRow L (result x i)) u
def rightLabel (L R : M.obj) (v : Real M) :=
  chooseRow (Candidate L R) (fun i x => rightRow L (result x i)) v

def PairGraph (M : Model.{u}) (H : M.obj) (f g : Real M → Real M) :=
  (∀ z, M.mem z H ↔ ∃ x : Real M, z = M.ordered x.v (M.ordered (f x).v (g x).v)) ∧
  ∀ x : Real M, read M H x.v = M.ordered (f x).v (g x).v

theorem pair_graph {f g : Real M → Real M}
    (a' : RV (base M) (fun t => f (view M t)))
    (b' : RV (base M) (fun t => g (view M t))) :
    ∃ H, PairGraph M H f g := by
  obtain ⟨H,e⟩ := real_range (fun x => M.ordered x.v (M.ordered (f x).v (g x).v))
    ((RV.view (V.root _)).v.ord (a'.v.ord b'.v))
  refine ⟨H,e,fun x => ?_⟩
  apply pick_spec (p:=M.atPair H x.v) ((e _).mpr ⟨_,rfl⟩)
  intro y h
  obtain ⟨z,r⟩ := (e _).mp h
  obtain ⟨t,l⟩ := op_inj r
  obtain rfl := Real.ext t
  exact l

theorem label_graph (h : Borel (Candidate L R))
    (d : Chart (fun i x => Total x i) (fun i x => leftRow L (result x i)))
    (e : Chart (fun i x => Total x i) (fun i x => rightRow L (result x i)))
    (u v : Real M) :
    ∃ H, PairGraph M H (leftLabel L R u) (rightLabel L R v) ∧
      BitCode (leftLabel L R u) ∧ BitCode (rightLabel L R v) := by
  have t : ∀ i x, first (Candidate L R) i x → Total x i := fun _ _ q => q.1.1
  have p' := d.restrict t
  have q' := e.restrict t
  obtain ⟨H,j'⟩ := pair_graph (f:=leftLabel L R u) (g:=rightLabel L R v)
    (row_rv h p' u (RV.view (V.root M))) (row_rv h q' v (RV.view (V.root M)))
  exact ⟨H,j',row_bits h p' u,row_bits h q' v⟩

end IU883.Global
