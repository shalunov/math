import IU11121RecursiveUnions
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Solution (V : ZFCModel.{0}) (i d A B C r : V.obj) :=
  (∀ n, V.mem n V.omega → ∃ a, V.atPair r n a) ∧
  (∀ n a b, V.atPair r n a → V.atPair r n b → a = b) ∧
  ∀ n a, V.atPair r n a → V.mem a d ∧ Computation V i A B C n a r

theorem solve (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (prog : Program V i Q U A B C) :
    ∃ r, Solution V i d A B C r := by
  obtain ⟨M,pr⟩ := V.cartesian V.omega d
  obtain ⟨P,hP⟩ := V.relate M (V.power M) (push i (push A (push B (V.env C))))
    (fun z => ∃ n a, z 0 = V.ordered n a ∧ Computation V (z 2) (z 3) (z 4) (z 5) n a (z 1))
    (by unfold Computation Below Uses; sets16410)
  obtain ⟨r,br,mx⟩ := saturate V M P
  have inside (m a) (ma : V.atPair r m a) := ((prod_mem (V := V) pr).mp (br.1 _ ma)).2
  have bound (n m) (e : V.atPair C n m) := ((prod_mem sq).mp (prog.2.2.1 _ e)).2
  refine ⟨r,?_,br.2.1,?_⟩
  · intro l hl
    by_contra no
    obtain ⟨H,hH⟩ := V.cut V.omega (V.env r)
      (fun z => ¬ ∃ a, V.atPair (z 1) (z 0) a) (by sets16410)
    obtain ⟨n,hn,minimal⟩ := prog.2.2.2.2.2 H (fun _ m => ((hH _).mp m).1) ⟨_,(hH _).mpr ⟨hl,no⟩⟩
    obtain ⟨nw,bad⟩ := (hH _).mp hn
    have dom (m) (e : V.atPair C n m) : ∃ a, V.atPair r m a := by
      by_contra h
      exact minimal _ e ((hH _).mpr ⟨bound _ _ e,h⟩)
    obtain ⟨a,ma,ev⟩ := compute bi prod sq prog nw dom inside br.2.1
    have na := (prod_mem (V := V) pr).mpr ⟨nw,ma⟩
    exact bad (mx _ _ na ⟨r,fun _ h => h,(rel_all hP _ _).mpr
      ⟨na,(V.laws.power_spec _ _).mpr br.1,n,a,rfl,ev⟩⟩)
  intro n a e
  obtain ⟨t,sub,h⟩ := br.row e
  obtain ⟨_,_,m,b,eq,dom,read⟩ := (rel_all hP _ _).mp h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  refine ⟨inside _ _ e,fun l edge => ?_,?_⟩
  · obtain ⟨b,m⟩ := dom _ edge
    exact ⟨b,sub _ m⟩
  intro x y hx hy
  have use : Uses V C n t x y ↔ Uses V C n r x y := by
    refine ⟨fun ⟨m,b,edge,z,hb⟩ => ⟨m,b,edge,sub _ z,hb⟩,?_⟩
    rintro ⟨m,b,edge,z,hb⟩
    obtain ⟨l,ml⟩ := dom _ edge
    obtain rfl := br.2.1 _ _ _ z (sub _ ml)
    exact ⟨m,b,edge,ml,hb⟩
  rw [← use]
  exact read _ _ hx hy

theorem Solution.root (sol : Solution V i d A B C r)
    (sq : ProdSet V.toSets V.omega V.omega Q) (sc : V.sub C Q)
    (hn : V.mem n V.omega) : ∃ a, V.mem a d ∧ V.atPair r n a ∧ Decodes V i A B C n a := by
  obtain ⟨a,na⟩ := sol.1 _ hn
  refine ⟨_,(sol.2.2 _ _ na).1,na,?_⟩
  intro x y hx hy
  obtain ⟨v,hv⟩ := V.cut V.omega (push r (push x (V.env y)))
    (fun z => ∃ b, V.atPair (z 1) (z 0) b ∧ V.atPair b (z 2) (z 3)) (by sets16410)
  have row (l b) (hl : V.mem l V.omega) (m : V.atPair r l b) :
      V.mem l v ↔ V.atPair b x y := by
    refine (hv _).trans ⟨?_,fun h => ⟨hl,b,m,h⟩⟩
    rintro ⟨_,c,e,h⟩
    obtain rfl := sol.2.1 _ _ _ m e
    exact h
  refine ⟨v,⟨fun _ m => ((hv _).mp m).1,?_⟩,row _ _ hn na⟩
  intro l hl
  obtain ⟨b,m⟩ := sol.1 _ hl
  have eq : Seen V C l v ↔ Uses V C l r x y := by
    constructor
    · rintro ⟨u,e,h⟩
      obtain ⟨_,c,z,w⟩ := (hv _).mp h
      exact ⟨u,c,e,z,w⟩
    rintro ⟨u,c,e,z,w⟩
    exact ⟨u,e,(row _ _ ((prod_mem sq).mp (sc _ e)).2 z).mpr w⟩
  rw [row _ _ hl m,eq]
  exact (sol.2.2 _ _ m).2.2 _ _ hx hy

theorem interpret (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (prog : Program V i Q U A B C)
    (hn : V.mem n V.omega) : ∃ a, V.mem a d ∧ Decodes V i A B C n a := by
  obtain ⟨_,sol⟩ := solve bi prod sq prog
  obtain ⟨a,ma,_,read⟩ := sol.root sq prog.2.2.1 hn
  exact ⟨a,ma,read⟩

end
end IU11121.Spectra.Recursive
