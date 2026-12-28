import IU11121RowsFullWeights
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


theorem full_condition (std : StandardApp V) (κ : Measured.Kind) (sc : Scale V.toSets Φ N) :
    ∃ p, InternalTree.Condition V.toSets κ Φ N p ∧
      ∀ q, InternalTree.Condition V.toSets κ Φ N q → InternalTree.Refines V.toSets q p := by
  obtain ⟨T,allT⟩ := all_nodes std κ sc
  obtain ⟨p,mp,entry⟩ := full_entries std sc allT
  have nil (x) : V.sub V.empty x := fun _ h => (V.laws.empty_spec _ h).elim
  have em : V.Map V.empty V.empty V.two :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  have root := (allT V.empty).mpr ⟨V.empty,V.laws.infinity.1.1,⟨_,em⟩,
    fun _ h => (V.laws.empty_spec _ h).elim⟩
  refine ⟨p,⟨T,V.empty,⟨⟨_,mp⟩,root,?_⟩,?_,?_⟩,?_⟩
  · intro s ms
    obtain ⟨k,P,nd,box,cell⟩ := entry _ ms
    exact ⟨nil _,fun v i h _ _ => (allT _).mpr ⟨i,h⟩,k,k,V.empty,P,cell,nd,
      unrestricted_creature Φ nd.1 box,fun _ => (box _).trans (every_word sc allT nd)⟩
  · intro m mm
    refine ⟨m,mm,?_⟩
    intro s k n g P ms cell h
    rw [(full_shape (entry s ms) cell).2.1]
    exact h
  · have mo : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
    obtain ⟨f,mf,we⟩ := fixed_map mo T
    refine ⟨V.one,mo,one_ne V.laws,fun _ _ => ⟨f,V.one,V.one,mf,mo,one_ne V.laws,?_,
      fun _ m => m,?_,?_⟩⟩
    · rw [we _ root]
      exact (mul_iff (A:=1) (B:=1)).mpr (by rw [mul_one];rfl)
    · intro s ms
      rw [we _ ms]
      exact fun _ m => m
    intro s k n g P ms cell _
    obtain ⟨nd,_,_,box⟩ := full_shape (entry s ms) cell
    exact full_local std sc allT we ms nd box g
  rintro q ⟨U,r,⟨⟨Y,mq⟩,_,tr⟩,_,_⟩ s ⟨v,m⟩
  obtain ⟨_,_,i,l,a,B,cq,nd,cr,_⟩ := tr s (pair_domain mq m).1
  have ms := (allT s).mpr ⟨_,nd⟩
  obtain ⟨j,C,nj,box,cp⟩ := entry _ ms
  obtain rfl := node_level nd nj
  refine ⟨⟨_,(mp.2 _ ms).2⟩,?_⟩
  intro k n g P cell
  unfold InternalTree.Cell at cell cq
  obtain ⟨ek,e₁⟩ := ordered_inj (M:=V) (cell.symm.trans cq)
  obtain ⟨en,e₂⟩ := ordered_inj (M:=V) e₁
  obtain ⟨eg,ep⟩ := ordered_inj (M:=V) e₂
  subst k n g P
  exact ⟨_,_,_,cp,cr.2.1,nil _,fun w mw => (box _).mpr (cr.2.2.2.2.1 _ mw).1⟩

theorem actual_tree_generic (std : StandardApp V) [Countable V.obj] (κ : Measured.Kind) :
    ∃ Φ N, Scale V.toSets Φ N ∧
      ∃ (A : Presentation (V := V) (InternalTree.order V.toSets κ Φ N)) (G : Set V.obj)
        (g : Forcing.Generic (InternalTree.order V.toSets κ Φ N) G),
        Countable (extension A g).obj ∧ StandardApp (extension A g) ∧
        (∀ x, ∃ t, (extension A g).Val (filterObj A g) (check A g t) x) ∧
        ∀ s φ, Formula.holds (extension A g).mem (g.name ∘ s) φ ↔
          Forcing.Seen G (Forcing.Forces (InternalTree.order V.toSets κ Φ N) s φ) := by
  obtain ⟨Φ,N,sc⟩ := internal_tree_scale V
  obtain ⟨p,hp,_⟩ := full_condition std κ sc
  obtain ⟨A,G,_,g,h⟩ := tree_extension std κ Φ N p hp
  exact ⟨Φ,N,sc,A,G,g,h⟩

end
end IU11121.Spectra.FreshRows
