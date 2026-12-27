import PermJoinImage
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
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v l m : Γ → B.obj}
variable {i j : M.obj}

def Seen (M : Sets.{u}) (R x y i j : M.obj) :=
  ∃ p q w t, M.atPair x i p ∧ M.atPair y j q ∧ M.mem w p ∧ M.mem t q ∧ M.atPair R w t

theorem dSeen (R : B.obj) (dx : V A u) (dy : V A v) (di : V A l) (dj : V A m) :
    D A (fun a => Seen B.toSets R (u a) (v a) (l a) (m a)) := by
  unfold Seen IU16410.Sets.atPair
  fo

include z
theorem seen_iff (cr : CodesRed M C R) (hx : tuple M C I x) (hy : tuple M C J y)
    (a' : M.mem i I) (b' : M.mem j J) :
    Seen M R x y i j ↔ Mark M x y i j := by
  have xi := hx.1.2 i a'
  have yj := hy.1.2 j b'
  have e (w t) (u : M.mem w (M.app x i)) (v : M.mem t (M.app y j)) :=
    cr w ((z.power_spec _ _).mp xi.1 w u) t ((z.power_spec _ _).mp yj.1 t v)
  constructor
  · rintro ⟨p,q,w,t,a₁,a₂,u,v,h⟩
    rw [← z.app_eq hx.1 a₁] at u
    rw [← z.app_eq hy.1 a₂] at v
    exact ⟨w,t,u,v,(e w t u v).mp h⟩
  · rintro ⟨w,t,u,v,h⟩
    exact ⟨_,_,w,t,xi.2,yj.2,u,v,(e _ _ u v).mpr h⟩

/-- Recover both supports and the surjection by separation and replacement
from the actual comparison table, whenever a row hits at most one column. -/
theorem extract (cr : CodesRed M C R) (hx : tuple M C I x) (hy : tuple M C J y)
    (disjoint : ∀ i, M.mem i I → ∀ j, M.mem j J → Mark M x y i j →
      ∀ k, M.mem k J → Mark M x y i k → k = j) :
    ∃ U K L δ, M.sub U I ∧ M.sub K J ∧
      (∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) ∧
      M.Map δ U K ∧ M.Onto δ U K ∧ Pattern M I J U δ x y ∧
      (∀ i, M.mem i U ↔ M.mem i I ∧ ∃ j, M.mem j J ∧ Mark M x y i j) ∧
      (∀ j, M.mem j K ↔ M.mem j J ∧ ∃ i, M.mem i I ∧ Mark M x y i j) := by
  let B := Link.carrier z
  have p : D (base B) (fun i => ∃ j, M.mem j J ∧ Seen M R x y i j) :=
    D.ex (((V.last _).mem (V.const J)).and
      (dSeen R (V.const x) (V.const y) (V.root B).up (V.last _)))
  have q : D (base B) (fun j => ∃ i, M.mem i I ∧ Seen M R x y i j) :=
    D.ex (((V.last _).mem (V.const I)).and
      (dSeen R (V.const x) (V.const y) (V.last _) (V.root B).up))
  obtain ⟨U,hu⟩ := IU823FO.sep I p
  obtain ⟨K,hk⟩ := IU823FO.sep J q
  obtain ⟨L,hl⟩ := z.complement J K
  have u : M.sub U I := fun _ m => ((hu _).mp m).1
  have k : M.sub K J := fun _ m => ((hk _).mp m).1
  obtain ⟨δ,hd,eq⟩ := unique_graph z (X:=U) (Y:=K) (R:=Seen M R x y)
    (dSeen R (V.const x) (V.const y) (V.root B).up (V.last _)) (by
      intro i m
      obtain ⟨mi,j,mj,s⟩ := (hu _).mp m
      exact ⟨j,(hk _).mpr ⟨mj,i,mi,s⟩,s⟩)
    (fun i m j n h l w t =>
      disjoint i (u _ m) j (k _ n) ((seen_iff z cr hx hy (u _ m) (k _ n)).mp h)
        l (k _ w) ((seen_iff z cr hx hy (u _ m) (k _ w)).mp t))
  have pat : Pattern M I J U δ x y := by
    intro i m j n
    constructor
    · intro s
      have mi := (hu _).mpr ⟨m,j,n,(seen_iff z cr hx hy m n).mpr s⟩
      have b' := k _ (hd.2 _ mi).1
      exact ⟨mi,disjoint _ m _ n s _ b' ((seen_iff z cr hx hy m b').mp (eq _ mi))⟩
    · rintro ⟨h,rfl⟩
      exact (seen_iff z cr hx hy m n).mp (eq _ h)
  refine ⟨U,K,L,δ,u,k,hl,hd,?_,pat,?_,?_⟩
  · intro j m
    obtain ⟨mj,i,mi,e⟩ := (hk _).mp m
    exact ⟨i,(pat _ mi _ mj).mp ((seen_iff z cr hx hy mi mj).mp e)⟩
  · intro i
    rw [hu]
    exact and_congr_right fun mi => exists_congr fun _ => and_congr_right fun mj =>
      seen_iff z cr hx hy mi mj
  · intro j
    rw [hk]
    exact and_congr_right fun mj => exists_congr fun _ => and_congr_right fun mi =>
      seen_iff z cr hx hy mi mj

omit z in
theorem read_parameter (h : Pattern M I J U δ x y) (u : M.sub U I) (k : M.sub K J)
    (hd : M.Map δ U K)
    (lower : ∀ i, M.mem i I → ∀ j, M.mem j J → Mark M x y i j →
      red M (M.app a i) (M.app b j)) :
    ∀ i, M.mem i U → red M (M.app a i) (M.app b (M.app δ i)) := by
  intro i m
  have p := u i m
  have q := k _ (hd.2 _ m).1
  exact lower i p _ q ((h i p _ q).mpr ⟨m,rfl⟩)
end IU874.PermJoin
