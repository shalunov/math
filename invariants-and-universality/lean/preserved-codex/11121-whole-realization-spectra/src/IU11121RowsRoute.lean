import IU11121RowsWire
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


theorem route_inputs (pr : ProdSet V.toSets k V.omega b) (sq : ProdSet V.toSets V.two V.omega j)
    (dk : V.sub d k) (low : V.mem V.omega d) (od : V.Ordinal d)
    (ss : V.sub s b) (mh : V.Map h s V.omega) (ih : V.InjOn h s)
    (mq : V.Map q j b) (cover : ∀ a, V.mem a s → ¬ RootRow V d a → ∃ z, V.mem z j ∧ V.app q z = a) :
    ∃ E u, V.mem E (V.power V.omega) ∧ V.Map u V.omega b ∧ Permitted V V.omega j d E u ∧
      ∀ a, V.mem a s → ((¬ V.mem (V.app h a) E ∧ V.app u (V.app h a) = a) ∨
        (V.mem (V.app h a) E ∧ V.mem (V.app u (V.app h a)) j ∧ V.app q (V.app u (V.app h a)) = a)) := by
  have small : V.sub V.two d := by
    have two : V.mem V.two V.omega :=
      V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
    exact od.1 _ (od.1 _ low _ two)
  obtain ⟨Y,py⟩ := V.cartesian d V.omega
  have yb : V.sub Y b := by
    intro a ma
    obtain ⟨m,n,mm,mn,rfl⟩ := (py _).mp ma
    exact (prod_mem pr).mpr ⟨dk _ mm,mn⟩
  have jy : V.sub j Y := by
    intro a ma
    obtain ⟨m,n,mm,mn,rfl⟩ := (sq _).mp ma
    exact (prod_mem (V := V) py).mpr ⟨small _ mm,mn⟩
  obtain ⟨E,hE⟩ := V.cut V.omega (push h (push s (V.env Y)))
    (fun z => ∃ a, V.mem a (z 2) ∧ V.atPair (z 1) a (z 0) ∧ ¬ V.mem a (z 3)) (by sets16410)
  obtain ⟨r,hr⟩ := V.relate V.omega Y (push h (push j (push E (V.env q))))
    (fun z => (V.mem (z 0) (z 4) → V.mem (z 1) (z 3)) ∧
      ∀ a, V.atPair (z 2) a (z 0) →
        ((¬ V.mem (z 0) (z 4) ∧ z 1 = a) ∨ (V.mem (z 0) (z 4) ∧ V.atPair (z 5) (z 1) a)))
    (by sets16410)
  obtain ⟨u,mu,ev⟩ := select hr (by
    intro n mn
    by_cases hit : V.mem n E
    · obtain ⟨_,a,ma,ha,miss⟩ := (hE _).mp hit
      have no : ¬ RootRow V d a := by
        rintro ⟨r,t,mr,rfl⟩
        exact miss ((prod_mem (V := V) py).mpr ⟨mr,((prod_mem pr).mp (ss _ ma)).2⟩)
      obtain ⟨z,mz,eq⟩ := cover _ ma no
      refine ⟨z,jy _ mz,fun _ => mz,?_⟩
      intro y hy
      have eq' := ih a y ma (pair_domain mh hy).1 ((map_at mh ha).trans (map_at mh hy).symm)
      exact .inr ⟨hit,eq.trans eq' ▸ (mq.2 _ mz).2⟩
    by_cases old : ∃ a, V.atPair h a n
    · obtain ⟨a,ha⟩ := old
      have ma := (pair_domain mh ha).1
      have my : V.mem a Y := by_contra fun m => hit ((hE _).mpr ⟨mn,a,ma,ha,m⟩)
      refine ⟨a,my,fun e => (hit e).elim,?_⟩
      intro y hy
      exact .inl ⟨hit,ih a y ma (pair_domain mh hy).1 ((map_at mh ha).trans (map_at mh hy).symm)⟩
    exact ⟨_,(prod_mem (V := V) py).mpr ⟨low,V.laws.infinity.1.1⟩,
      fun e => (hit e).elim,fun y hy => (old ⟨y,hy⟩).elim⟩)
  refine ⟨E,u,(V.laws.power_spec _ _).mpr (fun _ m => ((hE _).mp m).1),
    ⟨mu.1,fun _ m => ⟨yb _ (mu.2 _ m).1,(mu.2 _ m).2⟩⟩,?_,?_⟩
  · intro n y mn hy
    rw [← map_at mu hy]
    exact ⟨(ev _ mn).1,(py _).mp (mu.2 _ mn).1⟩
  intro a ma
  obtain ⟨mn,hn⟩ := mh.2 a ma
  have m := ev _ mn
  exact (m.2 _ hn).imp id (fun e => ⟨e.1,m.1 e.1,map_at mq e.2⟩)

end
end IU11121.Spectra.FreshRows
