import B2InsidePoint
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

theorem rule_on_agreement (l : relativeHistoryRule V (sharpMarkedDefBase V B) i F x)
    (r : relativeHistoryRule V (sharpMarkedDefBase V B) i G y)
    (total : ∀ j, V.mem j i → ∃ z, V.atPair F j z)
    (total' : ∀ j, V.mem j i → ∃ z, V.atPair G j z)
    (eq : ∀ j, V.mem j i → ∀ z w, V.atPair F j z → V.atPair G j w → z = w) : x = y := by
  by_cases a : ∃ j, V.mem j i ∧ i = V.succ j
  · obtain ⟨j,m,h⟩ := a
    obtain ⟨z,t⟩ := total j m
    obtain ⟨w,u⟩ := total' j m
    obtain rfl := eq _ m _ _ t u
    obtain ⟨_,_,uniq⟩ := sharp_marked_def_base_exists_unique V B z
    exact (uniq _ (l.1 _ _ m h t)).trans (uniq _ (r.1 _ _ m h u)).symm
  apply V.laws.ext
  intro z
  rw [l.2 a,r.2 a]
  constructor
  · rintro ⟨j,b,m,t,k⟩
    obtain ⟨w,u⟩ := total' j m
    exact ⟨_,_,m,u,eq _ m _ _ t u ▸ k⟩
  rintro ⟨j,b,m,t,k⟩
  obtain ⟨w,u⟩ := total j m
  exact ⟨_,_,m,u,(eq _ m _ _ u t).symm ▸ k⟩

theorem rowStock.agree (o : V.Ordinal a) (l : rowStock V B a F) (r : rowStock V B a G) :
    ∀ i, V.mem i a → ∀ x y, V.atPair F i x → V.atPair G i y → x = y := by
  obtain ⟨K,w⟩ := V.cut a (push F (V.env G))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ x ≠ y)
    (by int16410)
  intro i m x y t u
  by_contra ne
  obtain ⟨b,d,k⟩ := V.laws.foundation K (nonempty_set ((w _).mpr ⟨m,x,y,t,u,ne⟩))
  obtain ⟨q,f,g,bf,bg,n⟩ := (w _).mp d
  exact n (rule_on_agreement ((l _ q).2 _ bf) ((r _ q).2 _ bg)
    (fun _ v => (l _ (o.1 _ q _ v)).1) (fun _ v => (r _ (o.1 _ q _ v)).1)
    fun j jb z z' c c' => Classical.byContradiction fun e =>
      k _ jb ((w j).mpr ⟨o.1 _ q _ jb,z,z',c,c',e⟩))

theorem insidePoint.correct (o : V.Ordinal a) (d : insidePoint V I B a x)
    (t : relativeLast V (sharpMarkedDefBase V B) a y) : x = y := by
  obtain ⟨F,_,f,l⟩ := d
  obtain ⟨G,⟨_,_,rfl,m,h⟩,u⟩ := t
  have g : rowStock V B a G := fun i w =>
    ⟨⟨_,(m.2 i ((V.mem_succ _ _).mpr (.inl w))).2⟩,h i⟩
  exact rule_on_agreement l (h _ _ u) (fun _ w => (f _ w).1)
    (fun _ w => (g _ w).1) (f.agree o g)

theorem insidePoint.unique (o : V.Ordinal a) (d : insidePoint V I B a x)
    (t : insidePoint V I B a y) : x = y := by
  obtain ⟨z,u⟩ := sharp_marked_stage_exists V B a o
  exact (d.correct o u).trans (t.correct o u).symm

end IU13B2.Dyadic.InternalTree.Loom
