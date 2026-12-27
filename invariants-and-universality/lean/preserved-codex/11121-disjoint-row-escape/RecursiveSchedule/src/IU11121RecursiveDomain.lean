import IU11121RecursiveStage
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Domain (V : ZFCModel.{0}) (r A d : V.obj) :=
  ∀ x, V.mem x d ↔ V.mem x A ∧ ∃ y, V.atPair r x y

theorem domain (V : ZFCModel.{0}) (r A : V.obj) : ∃ d, Domain V r A d :=
  V.cut A (V.env r) (fun z => ∃ y, V.atPair (z 1) (z 0) y) (by sets16410)

variable {M P : V.obj}

theorem Built.first (br : Built V M P r) (pr : ProdSet V.toSets A B M)
    (dom : Domain V r A d) (hit : ∃ x, V.mem x d ∧ V.mem x X) :
    ∃ x y t, V.mem x d ∧ V.mem x X ∧ V.atPair r x y ∧ V.sub t r ∧
      V.atPair P (V.ordered x y) t ∧ ∀ m l, V.atPair t m l → ¬ V.mem m X := by
  obtain ⟨S,hs⟩ := V.cut r (V.env X) (fun z =>
    ∃ x y, z 0 = V.ordered x y ∧ V.mem x (z 1)) (by sets16410)
  obtain ⟨x,hx,mx⟩ := hit
  obtain ⟨_,y,e⟩ := (dom x).mp hx
  obtain ⟨z,t,hz,sz,sub,dis,ev⟩ := br.2.2 S ⟨_,e,(hs _).mpr ⟨e,x,y,rfl,mx⟩⟩
  obtain ⟨_,u,v,rfl,m⟩ := (hs _).mp sz
  exact ⟨u,v,t,(dom _).mpr ⟨((prod_mem pr).mp (br.1 _ hz)).1,v,hz⟩,m,hz,sub,ev,
    fun a b ab ha => dis _ ab ((hs _).mpr ⟨sub _ ab,a,b,rfl,ha⟩)⟩

theorem Built.pair {x a : V.obj} (br : Built V M P r) (pr : ProdSet V.toSets A B M)
    (dom : Domain V r A d) (edge : V.atPair r x a) : V.mem x d ∧ V.mem a B :=
  let h := (prod_mem pr).mp (br.1 _ edge)
  ⟨(dom x).mpr ⟨h.1,_,edge⟩,h.2⟩

def Lower (V : ZFCModel.{0}) (t x : V.obj) := ∃ q, V.mem q t ∧ ¬ V.mem q x

def Leaf (V : ZFCModel.{0}) (i a t : V.obj) (left : Bool) :=
  ∀ x y, V.mem x i → V.mem y i →
    (V.atPair a x y ↔ ¬ Lower V t (if left then x else y))

def Recipe (V : ZFCModel.{0}) (i p a k : V.obj) :=
  (∀ z, V.mem z a ↔ V.mem z p ∧ ¬ ∃ e, V.mem e k ∧ V.mem z e) ∨
    ((∀ e, ¬ V.mem e k) ∧ ∃ t, V.mem t i ∧ (Leaf V i a t true ∨ Leaf V i a t false))

def Plans (V : ZFCModel.{0}) (i p D r : V.obj) :=
  Domain V r (V.power p) D ∧
  (∀ a k l, V.atPair r a k → V.atPair r a l → k = l) ∧
  (∀ a k, V.atPair r a k → V.AtMost k V.omega ∧ V.sub k D ∧ Recipe V i p a k) ∧
  (∀ a k, V.sub a p → V.AtMost k V.omega → V.sub k D → Recipe V i p a k → V.mem a D) ∧
  ∀ X, (∃ a, V.mem a D ∧ V.mem a X) →
    ∃ a k, V.mem a D ∧ V.mem a X ∧ V.atPair r a k ∧ Disjoint V.toSets k X

theorem plans (V : ZFCModel.{0}) (i p : V.obj) : ∃ D r, Plans V i p D r := by
  obtain ⟨M,pr⟩ := V.cartesian (V.power p) (V.power (V.power p))
  obtain ⟨P,hP⟩ := V.relate M (V.power M) (push V.omega (push i (V.env p)))
    (fun z => ∃ a k, z 0 = V.ordered a k ∧ V.AtMost k (z 2) ∧
      (∀ e, V.mem e k → ∃ b, V.atPair (z 1) e b) ∧ Recipe V (z 3) (z 4) a k)
    (by unfold Recipe Leaf Lower; simp only [ite_true, Bool.false_eq_true, ite_false]; sets16410)
  obtain ⟨r,br,mx⟩ := saturate V M P
  obtain ⟨D,dom⟩ := domain V r (V.power p)
  refine ⟨D,r,dom,br.2.1,?_,?_,?_⟩
  · intro a k ak
    obtain ⟨t,sub,m⟩ := br.row ak
    obtain ⟨_,_,u,v,eq,sm,h,rc⟩ := (rel_all hP _ _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    refine ⟨sm,?_,rc⟩
    intro e he
    obtain ⟨b,eb⟩ := h _ he
    exact (br.pair pr dom (sub _ eb)).1
  · intro a k ap sm sub rc
    have ak := (prod_mem (V := V) pr).mpr ⟨(V.laws.power_spec _ _).mpr ap,
      (V.laws.power_spec _ _).mpr (fun e h => ((dom _).mp (sub _ h)).1)⟩
    exact (dom _).mpr ⟨(V.laws.power_spec _ _).mpr ap,mx a k ak
      ⟨r,fun _ h => h,(rel_all hP _ _).mpr ⟨ak,(V.laws.power_spec _ _).mpr br.1,a,k,rfl,
        sm,fun _ m => ((dom _).mp (sub _ m)).2,rc⟩⟩⟩
  intro X hit
  obtain ⟨a,k,t,ha,ma,ak,_,m,first⟩ := br.first pr dom hit
  obtain ⟨_,_,u,v,eq,_,h,_⟩ := (rel_all hP _ _).mp m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  refine ⟨_,_,ha,ma,ak,?_⟩
  intro e he
  obtain ⟨b,eb⟩ := h _ he
  exact first _ _ eb

end
end IU11121.Spectra.Recursive
