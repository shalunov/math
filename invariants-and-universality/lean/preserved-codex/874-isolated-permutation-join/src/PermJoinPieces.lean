import PermJoinGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v : Γ → B.obj}

def Copies (M : Sets.{u}) (L y r : M.obj) :=
  ∀ j, M.mem j L → ∃ d, M.atPair y j d ∧ M.atPair r j d

theorem dCopies (L : B.obj) (dy : V A u) (dr : V A v) :
    D A (fun t => Copies B.toSets L (u t) (v t)) := by
  unfold Copies
  apply D.all
  refine ((V.last _).mem (V.const _)).imp ?_
  apply D.ex
  exact (atD dy.up.up (V.last _).up (V.last _)).and (atD dr.up.up (V.last _).up (V.last _))

include z
theorem copies_iff (lj : M.sub L J) (hy : M.Map y J X) (hr : M.Map r L Y) :
    Copies M L y r ↔ ∀ j, M.mem j L → M.app y j = M.app r j := by
  constructor
  · intro c j m
    obtain ⟨_,e,k⟩ := c _ m
    exact (z.app_eq hy e).trans (z.app_eq hr k).symm
  · intro e j m
    exact ⟨_,(z.graph_iff hy (lj _ m)).mpr (e _ m),(hr.2 _ m).2⟩

theorem glue (hk : M.sub K J) (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (hy : M.Map y K C) (hr : M.Map r L C) :
    ∃ f, M.Map f J C ∧ Copies M K f y ∧ Copies M L f r := by
  let B := Link.carrier z
  let u (j d) := (M.mem j K ∧ M.atPair y j d) ∨ (M.mem j L ∧ M.atPair r j d)
  have p : D (base B).up (fun t => u t.1 t.2) := by
    have l := (V.root B).up
    exact ((l.mem (V.const K)).and (atD (V.const y) l (V.last _))).or
      ((l.mem (V.const L)).and (atD (V.const r) l (V.last _)))
  have e (j d) (a : u j d) : (M.mem j K → M.app y j = d) ∧
      (M.mem j L → M.app r j = d) := by
    rcases a with ⟨m,h⟩|⟨m,h⟩
    · exact ⟨fun _ => z.app_eq hy h,fun n => False.elim (((hl _).mp n).2 m)⟩
    · exact ⟨fun n => False.elim (((hl _).mp m).2 n),fun _ => z.app_eq hr h⟩
  have total (j) (m : M.mem j J) : ∃ d, M.mem d C ∧ u j d := by
    by_cases h : M.mem j K
    · exact ⟨_,(hy.2 _ h).1,.inl ⟨h,(hy.2 _ h).2⟩⟩
    · have n := (hl j).mpr ⟨m,h⟩
      exact ⟨_,(hr.2 _ n).1,.inr ⟨n,(hr.2 _ n).2⟩⟩
  have single (j) (m : M.mem j J) (d) (_ : M.mem d C) (a : u j d)
      (w) (_ : M.mem w C) (b : u j w) : w = d := by
    by_cases n : M.mem j K
    · exact ((e _ _ b).1 n).symm.trans ((e _ _ a).1 n)
    · have t := (hl j).mpr ⟨m,n⟩
      exact ((e _ _ b).2 t).symm.trans ((e _ _ a).2 t)
  obtain ⟨f,hf,a⟩ := unique_graph z p total single
  have lj : M.sub L J := fun _ m => ((hl _).mp m).1
  exact ⟨f,hf,(copies_iff z hk hf hy).mpr (fun j m => ((e _ _ (a _ (hk _ m))).1 m).symm),
    (copies_iff z lj hf hr).mpr (fun j m => ((e _ _ (a _ (lj _ m))).2 m).symm)⟩

theorem glue_tuple (hk : M.sub K J) (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (hy : tuple M C K y) (hr : tuple M C L r) :
    ∃ f, tuple M C J f ∧ Copies M K f y ∧ Copies M L f r := by
  obtain ⟨f,hf,k,l⟩ := glue z hk hl hy.1 hr.1
  have lj : M.sub L J := fun _ m => ((hl _).mp m).1
  refine ⟨f,⟨hf,?_⟩,k,l⟩
  intro j m
  by_cases n : M.mem j K
  · rw [(copies_iff z hk hf hy.1).mp k j n]
    exact hy.2 _ n
  · have t := (hl j).mpr ⟨m,n⟩
    rw [(copies_iff z lj hf hr.1).mp l j t]
    exact hr.2 _ t

theorem glue_unique {v : M.obj}
    (hk : M.sub K J) (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (hy : M.Map y K C) (hr : M.Map r L C)
    (hu : M.Map f J C) (hv : M.Map v J C)
    (ku : Copies M K f y) (lu : Copies M L f r)
    (kv : Copies M K v y) (lv : Copies M L v r) : f = v := by
  have lj : M.sub L J := fun _ m => ((hl _).mp m).1
  apply z.mapext hu hv
  intro j m
  by_cases n : M.mem j K
  · rw [(copies_iff z hk hu hy).mp ku _ n,(copies_iff z hk hv hy).mp kv _ n]
  · have t := (hl j).mpr ⟨m,n⟩
    rw [(copies_iff z lj hu hr).mp lu _ t,(copies_iff z lj hv hr).mp lv _ t]
end IU874.PermJoin
