import IU11121RowsTapeCapacity
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

theorem weight_induction (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k l : Iℕ V} (ct : AmbientCount V κ N p T B f g l.val)
    (tr : Truncation V κ N p T u b l.val)
    (last : ∀ s, V.mem s T → Node V.toSets κ N s l.val → amountAt V g s = amountAt V f s)
    (below : k ≤ l) : SupportsWeight V κ N T f g u b k.val := by
  have ind := V.induct
    (push N (push T (push f (push g (push u (push b (push l.val (V.env V.omega))))))))
    (fun z => ∀ j, V.mem j (z 8) → NatAdd V.toSets j (z 0) (z 7) →
      SupportsWeight V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) j)
    (by repeat' first | apply supportsWeightD std | apply codeNatAdd | apply D.every | apply D.imp | apply D.atom)
  obtain ⟨w,eq⟩ := internal_gap below
  refine ind ?_ ?_ _ w.num k.val k.num ((add_iff (A:=k) (B:=w)).mpr (congrArg Subtype.val eq))
  · intro j mj sum
    let a : Iℕ V := ⟨j,mj⟩
    have le := (add_iff (A:=a) (B:=0)).mp sum
    rw [add_zero] at le
    have sj : j = l.val := le.symm
    subst j
    apply (supports_iff ct tr).mpr
    intro s ms ns
    rw [last _ ms ns]
    exact mul_le_mul_of_nonneg_left (trunc_bound tr ms) (ProductSpace.N.nonneg _)
  intro i mi ih j mj sum
  let a : Iℕ V := ⟨j,mj⟩
  let b' : Iℕ V := ⟨i,mi⟩
  change NatAdd V.toSets a.val (V.succ b'.val) l.val at sum
  rw [← next_val,add_iff] at sum
  have eq' : l = a+1+b' := by
    rw [show l = a+(b'+1) from ProductSpace.N.ext sum]
    ring
  have le : a+1 ≤ l := by rw [eq'];exact le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  exact capacity_prev std sc tree ct tr (ProductSpace.N.lt.mp (step_le.mp le))
    (ih _ (a+1).num ((add_iff (A:=a+1) (B:=b')).mpr (congrArg Subtype.val eq')))

def TapeEnd (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T l w : V.obj) :=
  ∃ s, V.mem s T ∧ Node V.toSets κ N s l ∧ MatchesTape V p T s w

theorem tapeEndD (std : StandardApp V) (κ : Measured.Kind) (N p T l w : Nat) :
    V.D (fun z => TapeEnd V κ (z N) (z p) (z T) (z l) (z w)) := by
  unfold TapeEnd
  repeat' first | apply matchesTapeD std | apply codeNode std | apply D.atom | apply D.both | apply D.some

theorem TapeEnd.next (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (ml : V.mem l V.omega) (mw : V.Map w K V.two) (last : TapeEnd V κ N p T l w)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k) (hit : MatchesTape V p T s w)
    (kl : V.mem k l) :
    ∃ v, Child V.toSets κ N T s k v ∧ MatchesTape V p T v w := by
  have ol := ord_mem V.omega_ord ml
  obtain ⟨x,mx,nx,hx⟩ := last
  have sx := tape_chain std sc tr mw ms mx nd nx hit hx (ol.1 _ kl)
  have si : V.sub (V.succ k) l := by
    intro y my
    rcases (V.mem_succ _ _).mp my with m|rfl
    · exact ol.1 _ kl _ m
    exact kl
  obtain ⟨v,nv,vx⟩ := node_truncate sc nx (V.laws.infinity.1.2 _ nd.1) si
  have sv := node_compare sc nd nv nx sx vx (fun _ m => (V.mem_succ _ _).mpr (.inl m))
  have mv := (tr.2.2 _ mx).2.1 _ _ nv (join_sub (V:=V) (tr.2.2 _ ms).1 sv) vx
  exact ⟨v,⟨mv,nv,sv⟩,hx.initial vx⟩

end
end IU11121.Spectra.FreshRows
