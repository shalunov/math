import IU11121RowsAntichain
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem tier_small (P : Data V j x b c f g) (mn : V.mem n V.omega)
    (witness : ∀ i, V.mem i T → ∃ p, V.atPair u i p ∧ V.mem p b ∧
      V.mem (V.ordered V.one n) (V.app g p))
    (apart : ∀ i j, V.mem i T → V.mem j T → i ≠ j →
      ∀ p q, V.atPair u i p → V.atPair u j q → Orthogonal V g p q) :
    V.AtMost T V.omega := by
  obtain ⟨_,mg⟩ := P.probability.2.1
  have ns := V.laws.infinity.1.2 _ mn
  have no : ¬ V.AtMost (V.succ n) T := by
    rintro ⟨l,ml,inj⟩
    obtain ⟨a,_,ma,high⟩ := witness _ (ml.2 _ ((V.mem_succ n n).mpr (.inr rfl))).1
    obtain ⟨_,_,⟨_,_,ne,eq⟩,_⟩ := ((P.cut ma).2.1 _ high).1
    let m : N V := ⟨n,mn⟩
    have hm : 0 < m := N.pos.mpr (fun h => ne ((ordered_inj (M := V) eq).2.symm.trans h))
    obtain ⟨r,hr⟩ := V.relate V.omega b
      (push (V.succ n) (push l (push u (push g (V.env (V.ordered V.one n))))))
      (fun s => V.mem (s 0) (s 2) → ∃ i q, V.atPair (s 3) (s 0) i ∧
        V.atPair (s 4) i (s 1) ∧ V.atPair (s 5) (s 1) q ∧ V.mem (s 6) q) (by sets16410)
    obtain ⟨p,mp,read⟩ := select hr (by
      intro i _
      by_cases h : V.mem i (V.succ n)
      · obtain ⟨d,hd,md,hi⟩ := witness _ (ml.2 _ h).1
        exact ⟨_,md,fun _ => ⟨_,_,(ml.2 i h).2,hd,(mg.2 _ md).2,hi⟩⟩
      exact ⟨_,event_empty P.alg,fun hit => (h hit).elim⟩)
    have active (i) (hi : V.mem i (V.succ n)) :
        V.atPair u (V.app l i) (V.app p i) ∧ V.mem (frac 1 m) (V.app g (V.app p i)) := by
      have mi := V.omega_ord.1 _ ns _ hi
      obtain ⟨y,q,e,k,t,r⟩ := read i mi hi
      change V.atPair l i y at e
      change V.atPair g (V.app p i) q at t
      rw [map_at ml e,map_at mg t]
      exact ⟨k,r⟩
    refine incompatible_tier P mp hm (fun i _ hi => (active i hi).2) ?_
    intro i d hi hd
    have md := (num_card V ns).1.1 _ hi _ hd
    apply apart _ _ (ml.2 i hi).1 (ml.2 d md).1 _ _ _ (active _ hi).1 (active _ md).1
    intro e
    exact smaller (num_card V (V.omega_ord.1 _ ns _ hi)) hd
      (by rw [← inj _ _ hi md e];exact V.refl_bound _)
  obtain ⟨a,_,ma,le⟩ := below_cardinal (num_card V ns) no
  exact ZFCModel.trans le (sub_bound (V.omega_ord.1 _ (V.omega_ord.1 _ ns _ ma)))

theorem sparse_fibres (P : Data V j x b c f g)
    (witness : ∀ i, V.mem i I → ∃ p, V.atPair u i p ∧ Positive V.toSets b g p)
    (apart : ∀ i j, V.mem i I → V.mem j I → i ≠ j →
      ∀ p q, V.atPair u i p → V.atPair u j q → Orthogonal V g p q) :
    V.AtMost I V.omega := by
  obtain ⟨_,mg⟩ := P.probability.2.1
  obtain ⟨r,hr⟩ := V.relate V.omega I (push u (push b (push g (V.env V.one))))
    (fun z => ∃ p q, V.atPair (z 2) (z 1) p ∧ V.mem p (z 3) ∧ V.atPair (z 4) p q ∧
      V.mem (V.ordered (z 5) (z 0)) q) (by sets16410)
  apply cover_bound (r := r) ⟨V.omega_card,.inl rfl⟩ (V.refl_bound V.omega)
  · intro i mi
    obtain ⟨p,e,mp,ne⟩ := witness i mi
    obtain ⟨m,_,hi⟩ := threshold_inside (P.cut mp) ne
    exact ⟨_,m.num,(hr.2 _ _ m.num mi).mpr ⟨_,_,e,mp,(mg.2 _ mp).2,hi⟩⟩
  intro n mn T ht
  apply tier_small (u := u) P mn
  · intro i hi
    obtain ⟨mi,h⟩ := (ht i).mp hi
    obtain ⟨p,q,e,mp,t,hq⟩ := (hr.2 _ _ mn mi).mp h
    change V.atPair g p q at t
    exact ⟨p,e,mp,by rw [map_at mg t];exact hq⟩
  exact fun i d hi hd => apart i d ((ht i).mp hi).1 ((ht d).mp hd).1

end
end IU11121.Spectra.FreshRows
