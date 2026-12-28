import IU13BSuccessorCapture

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

theorem families (M : ZFCModel.{0}) (r : M.obj) :
    ∃ K H X Y, M.Map K M.omega X ∧ M.Map H M.omega Y ∧
      (∀ j, M.mem j M.omega → TailSet M M.omega (C M) r j (M.app K j)) ∧
      ∀ j, M.mem j M.omega → ExtensionMap M M.omega (C M) r j (M.app H j) := by
  obtain ⟨Y,t⟩ := M.map_space (C M) (C M)
  let a := push M.omega (push (C M) (M.env r))
  obtain ⟨U,u⟩ := M.relate M.omega (M.power (C M)) a
    (fun s => TailSet M (s 2) (s 3) (s 4) (s 0) (s 1)) (by
      unfold TailSet
      repeat first | apply dCoherent | apply ZFCModel.D.atom | apply ZFCModel.D.iff |
        apply ZFCModel.D.every | apply ZFCModel.D.both)
  obtain ⟨V,v⟩ := M.relate M.omega Y a
    (fun s => ExtensionMap M (s 2) (s 3) (s 4) (s 0) (s 1)) (by
      unfold ExtensionMap
      repeat first | apply dValues | apply ZFCModel.D.graph | apply ZFCModel.D.atPair |
        apply ZFCModel.D.every | apply ZFCModel.D.both | apply ZFCModel.D.imp)
  change M.Rel M.omega (M.power (C M)) U (TailSet M M.omega (C M) r) at u
  change M.Rel M.omega Y V (ExtensionMap M M.omega (C M) r) at v
  obtain ⟨K,m,k⟩ := select u fun j _ => by
    obtain ⟨Z,z⟩ := tail_set M r j
    exact ⟨Z,(M.laws.power_spec _ _).mpr (fun _ h => ((z _).mp h).1),z⟩
  obtain ⟨H,n,h⟩ := select v fun j _ => by
    obtain ⟨Z,z⟩ := build_map M r j
    exact ⟨Z,(t _).mpr z.1,z⟩
  exact ⟨K,H,_,_,m,n,k,h⟩

variable {T' B' A' : E.obj}
theorem assigned_trace (g : Generic (IU13B2.Dyadic.first M) G) (d : Follows e G R)
    (s : Stream E R) (top : ∀ U, E.mem U T' ↔ CantorOpen E U)
    (sigma : Generated E (C E) T' B') (tr : Traces E T' B' A') :
    ∃ W, E.mem W B' ∧ ∀ p ∈ G, ∀ x y, M.atPair p x y →
      (E.mem (e.j x) W ↔ E.atPair A' (e.j x) (e.j y)) := by
  obtain ⟨K,H,_,_,m,n,k,h⟩ := families E R
  obtain ⟨_,W,_,w,_,_,v⟩ := tr.union sigma m n (fun j a => closed s (k j a) top)
    (fun j a => continuous s a (h j a) top) (fun j a => zero g d s a (k j a) (h j a))
  refine ⟨W,w,?_⟩
  intro p t x y u
  obtain ⟨j,a,q⟩ := d p t _ _ u
  have mx := real_image e (inputs (g.valid _ t) u).1
  have my := real_image e (inputs (g.valid _ t) u).2
  refine v _ _ ⟨j,a,(k j a _).mpr ⟨mx,coherent a q⟩⟩ ?_
  intro i l r
  exact unique s l a ((h i l).1.2 _ mx).1 my (uniform s l (k i l) (h i l) r) q

/-- One Borel set works at all the earlier inputs, using the
actual graph of the first generic assignment. -/
theorem real_trace (g : Generic (IU13B2.Dyadic.first M) G) (i : Inclusion (Ext g) E)
    {Y : Set (Ext g).obj} (h : Generic (successor D g) Y) (z : Present i Y Z₁)
    (top : ∀ U, E.mem U T' ↔ CantorOpen E U) (sigma : Generated E (C E) T' B')
    (tr : Traces E T' B' A') :
    ∃ W, E.mem W B' ∧ ∀ x y, (Ext g).atPair (F g) (ck g x) (ck g y) →
      (E.mem (i.j (ck g x)) W ↔ E.atPair A' (i.j (ck g x)) (i.j (ck g y))) := by
  obtain ⟨r,c⟩ := combine (D := refresh D g) (m := real_assignment g) h z
  obtain ⟨W,w,a⟩ := assigned_trace g (follows g i h c)
    (stream (D := refresh D g) (m := real_assignment g) h c) top sigma tr
  refine ⟨W,w,?_⟩
  intro x y u
  obtain ⟨p,hp,t⟩ := (f_bit g x y).mp u
  exact a _ hp x y t

end IU13B.ModelBT.Wadge.Rank.Successor
