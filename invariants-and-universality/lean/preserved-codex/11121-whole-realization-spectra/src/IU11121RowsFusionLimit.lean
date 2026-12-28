import IU11121RowsFusionHistory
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

def FusionSample (V : ZFCModel.{0}) (κ : Measured.Kind) (N f q : V.obj) :=
  ∀ L : Iℕ V, ∃ n : Iℕ V, L ≤ n ∧ MatchBelow V κ N (V.app f n.val) q L.val

theorem sampled_guard (run : FusionRun V κ Φ N P r F f)
    (tree : InternalTree.Tree V.toSets κ Φ N q U r)
    (sample : FusionSample V κ N f q) (i : Iℕ V) :
    Guarded V q (V.app f i.val) i.val := by
  obtain ⟨_,mq⟩ := tree.1
  have witness (x z) (xz : V.atPair q x z) :
      ∃ p, Guarded V p (V.app f i.val) i.val ∧ V.atPair p x z ∧ V.app p x = V.app q x := by
    have mx := (pair_domain mq xz).1
    obtain ⟨k,nx⟩ := labelled tree mx
    let a : Iℕ V := ⟨k,nx.1⟩
    let l := (i+a)+1
    obtain ⟨n,ln,eq⟩ := sample l
    obtain ⟨⟨_,tr,_⟩,prev⟩ := run.2 n
    obtain ⟨_,mp⟩ := tr.1
    have kl : V.mem k l.val := ProductSpace.N.lt.mp
      ((le_add_of_nonneg_left (a:=a) (ProductSpace.N.nonneg i)).trans_lt (plus_incr _ ProductSpace.N.one_pos))
    have il : i < l := (le_add_of_nonneg_right (a:=i) (ProductSpace.N.nonneg a)).trans_lt
      (plus_incr _ ProductSpace.N.one_pos)
    exact ⟨_,prev i.val (ProductSpace.N.lt.mp (il.trans_le ln)),(eq _ _ nx kl _).mpr xz,
      match_value mp mq eq nx kl mx⟩
  constructor
  · rintro x ⟨z,xz⟩
    obtain ⟨p,h,px,e⟩ := witness _ _ xz
    obtain ⟨d,c⟩ := h.1 x ⟨z,px⟩
    exact ⟨d,fun k m g Q cell => c k m g Q (e.trans cell)⟩
  intro x z k m g Q xz cell
  obtain ⟨p,h,px,e⟩ := witness _ _ xz
  exact (h.2 x z k m g Q px (e.trans cell)).imp_left (fun a => e.symm.trans a)

theorem sampled_norm (run : FusionRun V κ Φ N P r F f)
    (tree : InternalTree.Tree V.toSets κ Φ N q U r)
    (all : ∀ i : Iℕ V, Guarded V q (V.app f i.val) i.val) :
    Norms V.toSets U q := by
  intro i mi
  let a : Iℕ V := ⟨i,mi⟩
  obtain ⟨T,tr,nn,_⟩ := (run.2 a).1
  obtain ⟨l,ml,tail⟩ := nn _ mi
  obtain ⟨_,mq⟩ := tree.1
  refine ⟨l,ml,?_⟩
  intro x k n g Q mx cell lk
  rcases (all a).2 x _ k n g Q (mq.2 _ mx).2 cell with e|ge
  · exact tail x k n g Q (refined_domain tr tree (all a).1 _ mx) (e.symm.trans cell) lk
  exact ge

theorem sampled_mass (run : FusionRun V κ Φ N P r F f)
    (tree : InternalTree.Tree V.toSets κ Φ N q U r)
    (sample : FusionSample V κ N f q) :
    Sustains V κ N q U r (1:Iℕ V).val (4:Iℕ V).val := by
  intro l ml
  let a : Iℕ V := ⟨l,ml⟩
  obtain ⟨n,_,eq⟩ := sample (a+1)
  obtain ⟨T,tr,_,_,ms,_⟩ := (run.2 n).1
  have pos := next_pos (fusionBase n)
  have h : Sustains V κ N (V.app f n.val) T r (1:Iℕ V).val (4:Iℕ V).val := by
    apply reduce_sustained tr.2.1 ms (pos.trans_le (sustain_le tr.2.1 ms))
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (plus_incr _ ProductSpace.N.one_pos).le (ProductSpace.N.nonneg _)
  apply match_attains tr tree eq (α:=a) _ (h _ ml)
  rw [next_val]
  exact fun _ m => m

theorem fusion_limit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (run : FusionRun V κ Φ N P r F f) :
    ∃ q U, InternalTree.Tree V.toSets κ Φ N q U r ∧ Norms V.toSets U q ∧
      Sustains V κ N q U r (1:Iℕ V).val (4:Iℕ V).val ∧
      InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q P ∧
      ∀ i : Iℕ V, Guarded V q (V.app f i.val) i.val := by
  obtain ⟨q,U,tr,sample⟩ := fusion_sample std sc run
  have all := sampled_guard run tr sample
  have nn := sampled_norm run tr all
  have ms := sampled_mass run tr sample
  obtain ⟨_,_,_,rp,_⟩ := (run.2 0).1
  exact ⟨q,U,tr,nn,ms,⟨U,r,tr,nn,sustained_positive tr.2.1 ProductSpace.N.one_pos ms⟩,
    InternalTree.trans _ (all 0).1 rp,all⟩

end
end IU11121.Spectra.FreshRows
