import IU11121RecursiveEncode
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem ray_event (bi : BorelI V.toSets i b) (rays : Rays V i A) (hn : V.mem n V.omega) :
    ∃ a, V.mem a b ∧ ∀ x, V.mem x i → (V.mem x a ↔ Below V A n x) := by
  obtain ⟨t,h,row⟩ := rays _ hn
  rcases h with rfl|ht
  · exact ⟨V.empty,sigma_empty bi.2.1,fun _ _ => iff_of_false (V.laws.empty_spec _)
      (fun ⟨_,m,_⟩ => V.laws.empty_spec _ ((row _).mp m))⟩
  obtain ⟨a,ray⟩ := ray_at V i t
  refine ⟨_,bi.2.2.1 _ ⟨_,ht,ray⟩,?_⟩
  obtain ⟨_,_,inside⟩ := bi.1
  intro x hx
  rw [ray,and_iff_right hx,cut_strict ((inside _).mp hx).1 ((inside _).mp ht).1]
  exact exists_congr fun q => and_congr (row q).symm Iff.rfl

def Uses (V : ZFCModel.{0}) (C n r x y : V.obj) :=
  ∃ m a, V.atPair C n m ∧ V.atPair r m a ∧ V.atPair a x y

def Computation (V : ZFCModel.{0}) (i A B C n a r : V.obj) :=
  (∀ m, V.atPair C n m → ∃ b, V.atPair r m b) ∧
  ∀ x y, V.mem x i → V.mem y i →
    (V.atPair a x y ↔ ¬ (Below V A n x ∨ Below V B n y ∨ Uses V C n r x y))

theorem children_union (sig : Sigma V.toSets p d)
    (bound : ∀ m, V.atPair C n m → V.mem m V.omega)
    (dom : ∀ m, V.atPair C n m → ∃ a, V.atPair r m a)
    (inside : ∀ m a, V.atPair r m a → V.mem a d)
    (uniq : ∀ m a b, V.atPair r m a → V.atPair r m b → a = b) :
    ∃ u, V.mem u d ∧ ∀ x y, V.atPair u x y ↔ Uses V C n r x y := by
  obtain ⟨T,hT⟩ := V.relate V.omega d (push C (push n (push r (V.env V.empty))))
    (fun z => (V.atPair (z 2) (z 3) (z 0) ∧ V.atPair (z 4) (z 0) (z 1)) ∨
      (¬ V.atPair (z 2) (z 3) (z 0) ∧ z 1 = z 5)) (by sets16410)
  obtain ⟨f,mf,val⟩ := select hT (by
    intro m _
    by_cases e : V.atPair C n m
    · obtain ⟨a,h⟩ := dom _ e
      exact ⟨_,inside _ _ h,.inl ⟨e,h⟩⟩
    exact ⟨_,sigma_empty sig,.inr ⟨e,rfl⟩⟩)
  obtain ⟨u,m,un⟩ := union_event sig mf
  refine ⟨u,m,?_⟩
  intro x y
  unfold Sets.atPair
  rw [un]
  constructor
  · rintro ⟨m,h,l⟩
    rcases val _ h with ⟨e,am⟩|⟨_,nil⟩
    · exact ⟨m,_,e,am,l⟩
    exact (V.laws.empty_spec _ ((show V.app f m = V.empty from nil) ▸ l)).elim
  rintro ⟨m,a,e,h,mxy⟩
  rcases val _ (bound _ e) with ⟨_,am⟩|⟨no,_⟩
  · exact ⟨m,bound _ e,(show a = V.app f m from uniq _ _ _ h am) ▸ mxy⟩
  exact (no e).elim

theorem compute (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (prog : Program V i Q U A B C)
    (hn : V.mem n V.omega)
    (dom : ∀ m, V.atPair C n m → ∃ a, V.atPair r m a)
    (inside : ∀ m a, V.atPair r m a → V.mem a d)
    (uniq : ∀ m a b, V.atPair r m a → V.atPair r m b → a = b) :
    ∃ a, V.mem a d ∧ Computation V i A B C n a r := by
  obtain ⟨_,_,cq,ra,rb,_⟩ := prog
  have sig := prod.2.1
  obtain ⟨a,ha,ea⟩ := ray_event bi ra hn
  obtain ⟨l,hl,el⟩ := ray_event bi rb hn
  obtain ⟨X,hX⟩ := V.cartesian a i
  obtain ⟨Y,hY⟩ := V.cartesian i l
  have mX := prod.2.2.1 X ⟨_,_,ha,bi.2.1.2.1,hX⟩
  have mY := prod.2.2.1 Y ⟨_,_,bi.2.1.2.1,hl,hY⟩
  obtain ⟨u,mu,eu⟩ := children_union sig
    (fun _ e => ((prod_mem sq).mp (cq _ e)).2) dom inside uniq
  obtain ⟨s,ds⟩ := difference V.laws p X
  obtain ⟨t,dt⟩ := difference V.laws s Y
  obtain ⟨w,dw⟩ := difference V.laws t u
  have diff := sig.2.2.1
  refine ⟨w,diff _ _ _ (diff _ _ _ (diff _ _ _ sig.2.1 mX ds) mY dt) mu dw,dom,?_⟩
  intro x y hx hy
  have read := eu x y
  unfold Sets.atPair at read ⊢
  rw [dw,dt,ds,prod_mem prod.1,prod_mem (V := V) hX,prod_mem (V := V) hY,
    ea _ hx,el _ hy,read]
  tauto

end
end IU11121.Spectra.Recursive
