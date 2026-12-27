import IU631Full
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}


variable {κ B W G E : M.obj} {Z : Real M}

theorem splitImage (u : Joint M κ B W Z G) {p : N M} {x : Real M} (t : Split p x) :
    Split p (images M G x) := by
  intro r h e
  rw [imageCol,imageCol,lo_cp,lo_cp] at e
  exact t r h ((reduction u r _ _).mp e)

theorem entryEq (u : Joint M κ B W Z G) {x X : Real M} {s : N M} {a : M.obj}
    (e : lo s = block M B a) (tx : Tail (col x s) X) :
    entry M (images M G x) s a = point M G B a X := by
  unfold entry point
  rw [imageCol,e,(clsEq _ _).mpr ((reduction u _ _ _).mpr tx)]

def Hit (M : Model.{u}) (W : M.obj) (Z : Real M) (x y v γ : M.obj) :=
  M.mem (M.ordered (ord3 M x y v) (M.ordered (cls Z) γ)) W

theorem sameBlock (joint : Joint M κ B W Z G)
    {a c d γ : M.obj} (ha : M.mem a κ) (hc : M.mem c κ) (hd : M.mem d κ)
    {X Y V : Real M} (xy : point M G B a X ≠ point M G B c Y)
    (xv : point M G B a X ≠ point M G B d V)
    (yv : point M G B c Y ≠ point M G B d V)
    (hγ : M.mem γ κ)
    (h : Hit M W Z (point M G B a X) (point M G B c Y) (point M G B d V) γ) :
    block M B a = block M B c ∧ block M B a = block M B d := by
  apply Classical.byContradiction
  intro mix
  obtain ⟨p,x,hp,hx,r,s,t,i,j,k⟩ := represented (r:=block M B a) (s:=block M B c)
    (t:=block M B d) mix X Y V
  have ax := entryEq joint (a:=a) r i
  have cy := entryEq joint (a:=c) s j
  have dv := entryEq joint (a:=d) t k
  apply noMixed joint p x hx
  refine ⟨a,c,d,⟨hp,ha,hc,hd,r,s,t⟩,validIff.mpr ⟨splitImage joint hx,?_⟩,γ,hγ,?_⟩
  · rw [ax,cy,dv]
    exact ⟨xy,xv,yv⟩
  · unfold input
    rw [ax,cy,dv]
    exact h

def Retained (M : Model.{u}) (κ E a : M.obj) :=
  ∃ t, M.mem t κ ∧ a = read M E t

theorem projection (κ E G B a : M.obj) :
    (∃ x : Real M, Area M κ E G B (M.ordered (cls x) a)) ↔ Retained M κ E a := by
  constructor
  · rintro ⟨x,t,y,h,hy⟩
    exact ⟨t,h,(op_inj (M:=M) hy).2⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨_,t,⟨M.empty, fun _ d => (M.empty_spec _ d).elim⟩,h,rfl⟩

def Confined (M : Model.{u}) (κ B W E A : M.obj) (Z : Real M) :=
  ∀ x y v γ, M.mem x A → M.mem y A → M.mem v A → x ≠ y → x ≠ v → y ≠ v →
    M.mem γ κ → Hit M W Z x y v γ →
    ∃ a c d, Retained M κ E a ∧ Retained M κ E c ∧ Retained M κ E d ∧
      block M B a = block M B c ∧ block M B a = block M B d ∧
      ∃ X Y V : Real M, x = M.ordered (cls X) a ∧ y = M.ordered (cls Y) c ∧
        v = M.ordered (cls V) d

/-- The color and the entire internal family of row reductions precede E. -/
theorem native_mixed_subset (ad : AD M) (l : Linear M κ) (ord : OrderedLaw M κ)
    (B : M.obj) (hw : Functional M W) :
    ∃ (Z : Real M) (G : M.obj), Joint M κ B W Z G ∧
      ∀ E, TagEmbedding M κ E →
        ∃ P A H, (∀ t, M.mem t P ↔ AllPairs M κ t) ∧
          (∀ t, M.mem t A ↔ Area M κ E G B t) ∧ M.sub A P ∧
          Bijection M P A H ∧ Confined M κ B W E A Z := by
  obtain ⟨z,g,j⟩ := jointEscape ad l ord B hw
  refine ⟨z,g,j,?_⟩
  intro E e
  obtain ⟨P,A,p,a,s,H,bh⟩ := fullArea e j
  refine ⟨P,A,H,p,a,s,bh,?_⟩
  intro x y v γ hx hy hv xy xv yv hγ hit
  obtain ⟨k,X,hk,rfl⟩ := (a _).mp hx
  obtain ⟨m,Y,hm,rfl⟩ := (a _).mp hy
  obtain ⟨n,V,hn,rfl⟩ := (a _).mp hv
  obtain ⟨u,w⟩ := sameBlock j (e.2.1 _ hk) (e.2.1 _ hm) (e.2.1 _ hn) xy xv yv hγ hit
  exact ⟨_,_,_,⟨k,hk,rfl⟩,⟨m,hm,rfl⟩,⟨n,hn,rfl⟩,u,w,_,_,_,rfl,rfl,rfl⟩

end IU631FO
