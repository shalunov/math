import IU13BCandidateTable

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

def Extensional (M : ZFCModel.{0}) (R : M.obj) :=
  ∀ i j, M.mem i M.omega → M.mem j M.omega →
    (∀ k, M.mem k M.omega → (M.atPair R k i ↔ M.atPair R k j)) → i = j

theorem distinct (l : Founded M R) (e : Extensional M R)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (p : Val M M.omega R i x) (q : Val M M.omega R j x) : i = j := by
  obtain ⟨T,f,ran,_,tab⟩ := table l
  obtain ⟨B,b⟩ := M.cut T (M.env f)
    (fun s => ∃ i j, M.atPair (s 1) i (s 0) ∧ M.atPair (s 1) j (s 0) ∧ ¬i = j)
    (by int16410)
  change ∀ z, M.mem z B ↔ M.mem z T ∧ ∃ a c, M.atPair f a z ∧ M.atPair f c z ∧ ¬a = c at b
  apply Classical.byContradiction
  intro ne
  have bx := (b x).mpr ⟨(ran _).mpr ⟨i,hi,p⟩,i,j,(tab _ _).mpr ⟨hi,p⟩,(tab _ _).mpr ⟨hj,q⟩,ne⟩
  obtain ⟨z,hz,min⟩ := M.laws.foundation B (nonempty_set bx)
  obtain ⟨_,a,c,u,v,d⟩ := (b _).mp hz
  have transfer {m n k} (s : M.atPair f m z) (t : M.atPair f n z)
      (hk : M.mem k M.omega) (r : M.atPair R k m) : M.atPair R k n := by
    obtain ⟨hm,pm⟩ := (tab _ _).mp s
    obtain ⟨hn,pn⟩ := (tab _ _).mp t
    obtain ⟨y,w,my⟩ := (pm.children hm).1 k hk r
    obtain ⟨k',hk',r',w'⟩ := (pn.children hn).2 _ my
    have eq : k' = k := Classical.byContradiction fun bad =>
      min y my ((b _).mpr ⟨(ran _).mpr ⟨k,hk,w⟩,k',k,(tab _ _).mpr ⟨hk',w'⟩,
        (tab _ _).mpr ⟨hk,w⟩,bad⟩)
    exact eq ▸ r'
  exact d (e a c ((tab _ _).mp u).1 ((tab _ _).mp v).1
    (fun _ hk => ⟨transfer u v hk,transfer v u hk⟩))

theorem collapse (l : Founded M R) (e : Extensional M R) :
    ∃ f T, CollapseOf M M.omega R f T ∧ M.InjOn f M.omega := by
  obtain ⟨T,f,ran,r,tab⟩ := table l
  obtain ⟨m,g⟩ := r.map (fun i hi => by
    obtain ⟨x,p⟩ := total l hi
    exact ⟨x,(ran _).mpr ⟨i,hi,p⟩,p,fun _ _ t => unique l hi t p⟩)
  refine ⟨f,T,⟨m,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,p⟩ := (ran x).mp hx
    exact ⟨i,hi,(tab _ _).mpr ⟨hi,p⟩⟩
  · intro x hx y hy
    obtain ⟨i,hi,p⟩ := (ran x).mp hx
    obtain ⟨j,hj,_,v⟩ := (p.children hi).2 _ hy
    exact (ran y).mpr ⟨j,hj,v⟩
  · intro i j x y hi hj s t
    have p := ((tab _ _).mp s).2
    have c := (((tab _ _).mp t).2).children hj
    constructor
    · intro d
      obtain ⟨z,w,hz⟩ := c.1 _ hi d
      exact unique l hi w p ▸ hz
    intro d
    obtain ⟨k,hk,a,b⟩ := c.2 _ d
    exact distinct l e hk hi b p ▸ a
  intro i j hi hj eq
  exact distinct l e hi hj (g _ hi) (eq.symm ▸ g _ hj)

theorem founded_of_collapse (c : CollapseOf M M.omega R f T) : Founded M R := by
  intro D d u
  obtain ⟨i,hi⟩ := u
  obtain ⟨A,h⟩ := M.cut T (push D (M.env f))
    (fun s => ∃ j, M.mem j (s 1) ∧ M.atPair (s 2) j (s 0)) (by int16410)
  change ∀ x, M.mem x A ↔ M.mem x T ∧ ∃ j, M.mem j D ∧ M.atPair f j x at h
  have a := c.1.2 _ (d i hi)
  obtain ⟨x,hx,min⟩ := M.laws.foundation A (nonempty_set ((h _).mpr ⟨a.1,i,hi,a.2⟩))
  obtain ⟨_,j,hj,v⟩ := (h _).mp hx
  refine ⟨j,hj,?_⟩
  intro k hk t
  have b := c.1.2 _ (d k hk)
  exact min _ ((c.2.2.2 _ _ _ _ (d k hk) (d j hj) b.2 v).mp t) ((h _).mpr ⟨b.1,k,hk,b.2⟩)

theorem extensional_of_collapse (c : CollapseOf M M.omega R f T)
    (inj : M.InjOn f M.omega) : Extensional M R := by
  intro i j hi hj s
  apply inj i j hi hj
  have step {a b} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
      (r : ∀ k, M.mem k M.omega → M.atPair R k a → M.atPair R k b) :
      M.sub (M.app f a) (M.app f b) := by
    intro x hx
    obtain ⟨k,hk,p⟩ := c.2.1 _ (c.2.2.1 _ (c.1.2 _ ha).1 _ hx)
    exact (c.2.2.2 _ _ _ _ hk hb p (c.1.2 _ hb).2).mp
      (r k hk ((c.2.2.2 _ _ _ _ hk ha p (c.1.2 _ ha).2).mpr hx))
  exact M.laws.ext _ _ fun x => ⟨step hi hj (fun _ h => (s _ h).mp) x,
    step hj hi (fun _ h => (s _ h).mpr) x⟩

end IU13B.ModelBT.Wadge.Projective.Candidate
