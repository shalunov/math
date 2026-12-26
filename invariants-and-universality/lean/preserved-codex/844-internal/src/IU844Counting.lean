import IU844FiniteChoice

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w n m A B C D E F X Y Z f g : M}
set_option maxHeartbeats 15000000

def Proper (X Y : M) : Prop :=
  ∃ f y, Maps f X Y ∧ InjectiveGraph f ∧ y ∈ᵐ Y ∧ ∀ x, ¬ App f x y

theorem Proper.pre (h : Proper X Y) (zf : ZF M) (inj : Injection Z X) :
    Proper Z Y := by
  obtain ⟨f,y,mf,if',hy,no⟩ := h
  obtain ⟨g,mg,ig⟩ := inj
  obtain ⟨t,mt,r⟩ := mg.compose mf zf
  have read : ∀ i k, App t i k → ∃ j, App g i j ∧ App f j k := by
    intro i k h
    obtain ⟨j,ij⟩ := mg.1.total (mt.1.domain h)
    obtain ⟨l,jl⟩ := mf.1.total (mg.2 _ _ (mg.1.domain ij) ij)
    obtain rfl := mt.1.unique h (r _ _ _ ij jl)
    exact ⟨j,ij,jl⟩
  refine ⟨t,y,mt,?_,hy,?_⟩
  · intro i j k a b
    obtain ⟨l,il,lk⟩ := read _ _ a
    obtain ⟨u,ju,uk⟩ := read _ _ b
    obtain rfl := if' l u k lk uk
    exact ig i j l il ju
  · intro i h
    obtain ⟨l,_,ly⟩ := read _ _ h
    exact no l ly

theorem Proper.post (h : Proper X Y) (zf : ZF M) (inj : Injection Y Z) :
    Proper X Z := by
  obtain ⟨f,y,mf,if',hy,no⟩ := h
  obtain ⟨g,mg,ig⟩ := inj
  obtain ⟨z,yz⟩ := mg.1.total hy
  obtain ⟨t,mt,r⟩ := mf.compose mg zf
  have read : ∀ i k, App t i k → ∃ j, App f i j ∧ App g j k := by
    intro i k h
    obtain ⟨j,ij⟩ := mf.1.total (mt.1.domain h)
    obtain ⟨l,jl⟩ := mg.1.total (mf.2 _ _ (mf.1.domain ij) ij)
    obtain rfl := mt.1.unique h (r _ _ _ ij jl)
    exact ⟨j,ij,jl⟩
  refine ⟨t,z,mt,?_,mg.2 _ _ hy yz,?_⟩
  · intro i j k a b
    obtain ⟨l,il,lk⟩ := read _ _ a
    obtain ⟨u,ju,uk⟩ := read _ _ b
    obtain rfl := ig l u k lk uk
    exact if' i j l il ju
  · intro i h
    obtain ⟨l,il,lz⟩ := read _ _ h
    exact no i (ig l y z lz yz ▸ il)

theorem FiniteIn.notProper (finite : FiniteIn w X) (zf : ZF M) (hw : Omega w) :
    ¬ Proper X X := by
  intro h
  obtain ⟨i,hi,eq⟩ := finite
  obtain ⟨f,y,mf,inj,hy,no⟩ := (h.pre zf eq.embeds).post zf (eq.inverse zf).embeds
  obtain ⟨j,s,_⟩ := hw.1.2 i hi
  obtain ⟨g,mg,pre,gy⟩ := zf.append mf s hy
  refine zf.pigeonhole hw hi s ⟨g,mg,?_⟩
  intro a b k ak bk
  rcases (s a).1 (mg.1.domain ak) with ai|ai <;> rcases (s b).1 (mg.1.domain bk) with bi|bi
  · exact inj _ _ k ((pre a ai k).1 ak) ((pre b bi k).1 bk)
  · subst b
    exact absurd (show App f a y from mg.1.unique bk gy ▸ (pre a ai k).1 ak) (no a)
  · subst a
    exact absurd (show App f b y from mg.1.unique ak gy ▸ (pre b bi k).1 bk) (no b)
  · exact ai.trans bi.symm

theorem FiniteIn.compare (p : FiniteIn w X) (q : FiniteIn w Y)
    (zf : ZF M) (hw : Omega w) : Injection X Y ∨ Proper Y X := by
  obtain ⟨i,hi,e⟩ := p
  obtain ⟨j,hj,f⟩ := q
  rcases zf.trichotomy hw hi hj with l|rfl|l
  · have em := (zf.transitiveNat hw hj i l).embeds zf
    exact .inl (((e.inverse zf).embeds.trans em zf).trans f.embeds zf)
  · exact .inl ((e.inverse zf).embeds.trans f.embeds zf)
  · have proper : Proper j i := by
      obtain ⟨g,mg,r⟩ := zf.graphOf (fun a b : M => a = b) j
        (fun ha hb => FO.eq ha hb) fun a _ => ⟨a,rfl,fun _ h => h.symm⟩
      refine ⟨g,j,⟨mg,?_⟩,?_,l,?_⟩
      · intro x y hx app
        exact ((r x y).1 app).2 ▸ zf.transitiveNat hw hi j l x hx
      · exact fun x y k a b => ((r x k).1 a).2.trans ((r y k).1 b).2.symm
      · intro x app
        exact zf.not_mem_self _ (((r x j).1 app).2 ▸ mg.domain app)
    exact .inr ((proper.pre zf (f.inverse zf).embeds).post zf e.embeds)

theorem ZF.pairMap (zf : ZF M) {R : M → M → M → Prop} (dr : Internal₃ R)
    (prod : Product A B X)
    (tot : ∀ a b, a ∈ᵐ A → b ∈ᵐ B → ∃! y, R a b y) :
    ∃ g, Graph g X ∧ ∀ p y, App g p y ↔
      ∃ a b, a ∈ᵐ A ∧ b ∈ᵐ B ∧ Ordered a b p ∧ R a b y := by
  let T := fun p y => ∃ a b, a ∈ᵐ A ∧ b ∈ᵐ B ∧ Ordered a b p ∧ R a b y
  have dt : Internal₂ T := by
    intro α u v hu hv
    unfold T
    repeat' first | apply dr | in_step
  have tt : ∀ p, p ∈ᵐ X → ∃! y, T p y := by
    intro p hp
    obtain ⟨a,b,ha,hb,e⟩ := (prod p).1 hp
    obtain ⟨y,r,un⟩ := tot a b ha hb
    refine ⟨y,⟨a,b,ha,hb,e,r⟩,?_⟩
    rintro v ⟨c,d,_,_,e',h⟩
    obtain ⟨rfl,rfl⟩ := e.inj e'
    exact un v h
  obtain ⟨g,mg,rep⟩ := zf.graphOf _ X dt tt
  refine ⟨g,mg,fun p y => (rep p y).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨a,b,ha,hb,e,_⟩ := h
  exact (prod p).2 ⟨a,b,ha,hb,e⟩

theorem Proper.product (h : Proper X Y) (zf : ZF M) (ne : InhabitedSet A)
    (px : Product X A B) (py : Product Y A C) : Proper B C := by
  obtain ⟨f,y,mf,inj,hy,no⟩ := h
  let R := fun x a p => ∃ z, App f x z ∧ Ordered z a p
  have dr : Internal₃ R := by
    intro α x a p hx ha hp
    unfold R
    inside
  have tot : ∀ x a, x ∈ᵐ X → a ∈ᵐ A → ∃! p, R x a p := by
    intro x a hx _
    obtain ⟨z,xz⟩ := mf.1.total hx
    obtain ⟨p,ep⟩ := zf.ordered z a
    refine ⟨p,⟨z,xz,ep⟩,?_⟩
    rintro q ⟨v,xv,eq⟩
    obtain rfl := mf.1.unique xz xv
    exact zf.ordered_unique eq ep
  obtain ⟨g,mg,rep⟩ := zf.pairMap dr px tot
  obtain ⟨a,ha⟩ := ne
  obtain ⟨p,ep⟩ := zf.ordered y a
  refine ⟨g,p,⟨mg,?_⟩,?_,(py p).2 ⟨y,a,hy,ha,ep⟩,?_⟩
  · intro i j _ ij
    obtain ⟨u,v,hu,hv,_,z,uz,e⟩ := (rep i j).1 ij
    exact (py j).2 ⟨z,v,mf.2 u z hu uz,hv,e⟩
  · intro i j k ik jk
    obtain ⟨u,v,_,_,e,z,uz,o⟩ := (rep i k).1 ik
    obtain ⟨u',v',_,_,e',z',uz',o'⟩ := (rep j k).1 jk
    obtain ⟨rfl,rfl⟩ := o.inj o'
    obtain rfl := inj _ _ _ uz uz'
    exact zf.ordered_unique e e'
  · intro x xp
    obtain ⟨u,_,_,_,_,z,uz,o⟩ := (rep x p).1 xp
    exact no u ((o.inj ep).1 ▸ uz)

end IU844
