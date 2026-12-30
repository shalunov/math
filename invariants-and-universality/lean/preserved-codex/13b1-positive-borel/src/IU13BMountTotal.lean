import IU13BMountMerge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}

namespace BoundedRead
variable (h : BoundedRead M V μ G J) (r : M.Rel V J I (Seen M Y μ))
include h r

theorem recognized (e : M.atPair I x y) :
    M.mem x V ∧ M.mem y J ∧ Seen M Y μ x y ∧ M.app G x = y := by
  obtain ⟨_,_,a,b,d⟩ := r.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) d
  have q := (r.2 _ _ a b).mp e
  obtain ⟨_,_,u,v⟩ := q
  exact ⟨a,b,(r.2 _ _ a b).mp e,h.sound u a v⟩

theorem closed : Approx M μ I := by
  intro x y e
  obtain ⟨_,_,⟨D,dy,k,g⟩,_⟩ := h.recognized r e
  have p z d (m : M.atPair μ z x) (l : M.atPair D z d) : M.atPair I z d := by
    have v := h.dom _ _ m
    have j := (h.sound k v l) ▸ (h.total _ v).2
    exact (r.2 z d v j).mpr ⟨D,dy,k,l⟩
  constructor
  · intro z m
    obtain ⟨d,l,b⟩ := (k _ _ g).1 _ m
    exact ⟨_,p _ _ m l,b⟩
  intro d b
  obtain ⟨z,m,l⟩ := (k _ _ g).2 _ b
  exact ⟨_,m,p _ _ m l⟩

theorem advance (xv : M.mem x V) (done : ∀ z, M.atPair μ z x → M.atPair I z (M.app G z)) :
    Approx M μ (M.adjoin I (M.ordered x (M.app G x))) := by
  have sub : M.sub I (M.adjoin I (M.ordered x (M.app G x))) :=
    fun _ m => (M.adjoin_iff _ _ _).mpr (.inl m)
  intro a b d
  rcases (M.adjoin_iff _ _ _).mp d with k|k
  · obtain ⟨u,v⟩ := h.closed r a b k
    constructor
    · intro z w
      obtain ⟨c,m,t⟩ := u _ w
      exact ⟨c,sub _ m,t⟩
    intro c t
    obtain ⟨z,w,m⟩ := v _ t
    exact ⟨z,w,sub _ m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
  constructor
  · exact fun z za => ⟨_,sub _ (done z za),(h.law _ xv _).mpr ⟨z,za,rfl⟩⟩
  intro c t
  obtain ⟨z,w,rfl⟩ := (h.law _ xv _).mp t
  exact ⟨z,w,sub _ (done z w)⟩

theorem covers (y : FiniteCore M Y) (vy : M.mem V Y) (jy : M.mem J Y) (iy : M.mem I Y)
    (xv : M.mem x V) : M.atPair I x (M.app G x) := by
  by_contra bad
  obtain ⟨U,u⟩ := M.cut V (push G (M.env I)) (fun s => ∃ t, M.atPair (s 1) (s 0) t ∧
    ¬ M.atPair (s 2) (s 0) t) (by sets16410)
  change ∀ a, M.mem a U ↔ M.mem a V ∧ ∃ t, M.atPair G a t ∧ ¬ M.atPair I a t at u
  obtain ⟨p,pu,l⟩ := h.wf U (fun _ m => ((u _).mp m).1)
    ⟨x,(u _).mpr ⟨xv,_,(h.total _ xv).1,bad⟩⟩
  obtain ⟨pv,t,e,no⟩ := (u _).mp pu
  have a := h.advance r pv (by
    intro z zp
    have v := h.dom _ _ zp
    by_contra q
    exact l _ ((u _).mpr ⟨v,_,(h.total _ v).1,q⟩) zp)
  have j := (h.total _ pv).2
  apply no
  rw [←h.unique _ _ e]
  have d := y.ordered (y.trans _ vy _ pv) (y.trans _ jy _ j)
  exact (r.2 _ _ pv j).mpr ⟨_,y.add _ iy _ d,a,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
end BoundedRead
end IU13B1.Neeman
