import IU13BMountRecord
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

def LayerAt (M : ZFCModel.{0}) (X w κ Λ F K : M.obj) :=
  (∀ n, M.mem n X → M.mem n w → ¬ TwoBack M X w n →
    ∃ A, M.mem A X ∧ ∃ B, M.mem B X ∧ RecordAt M X K n A B ∧
      AllRows M X n κ A ∧ AllRows M X n Λ B) ∧
  (∀ i, M.mem i X → M.mem i w → ∀ S, M.mem S X → ∀ C, M.mem C X →
    graphIn M X F S C → ∃ j, M.mem j X ∧ Following M X i j ∧
    ∃ n, M.mem n X ∧ Following M X j n ∧
    ∃ A, M.mem A X ∧ ∃ B, M.mem B X ∧ RecordAt M X K n A B ∧
      ColumnRows M X κ i j n S A ∧ ColumnRows M X Λ i j n C B)

theorem layer_iff (h : FiniteCore M X) (kx : M.mem κ X) (lx : M.mem Λ X)
    (fx : M.mem F X) (tx : M.mem K X) :
    LayerAt M X M.omega κ Λ F K ↔ Cylinders M κ Λ F K := by
  have x := h.trans _ h.nat
  constructor
  · rintro ⟨base,step⟩
    constructor
    · intro n A nw z c
      obtain ⟨U,a,B,b,r,y,v⟩ := base n (x _ nw) nw (fun q => z ((back_iff h nw).mp q))
      have d := (rows_iff h nw kx a).mp y
      have eq := M.laws.ext U A fun t => (d t).trans (c t).symm
      subst U
      exact ⟨B,r.read h tx (x _ nw) a b,(rows_iff h nw lx b).mp v⟩
    intro i S C A iw sc p
    have sx := arg_left h.trans fx sc
    have cx := edge_mem h.trans fx sc
    obtain ⟨j,jx,f,n,nx,g,U,a,B,b,r,y,v⟩ :=
      step i (x _ iw) iw S sx C cx ((graphIn_iff h.trans fx sx cx).mpr sc)
    obtain rfl := (following_iff h.trans (x _ iw) jx).mp f
    obtain rfl := (following_iff h.trans jx nx).mp g
    have d := (columnRows_iff h iw kx sx a).mp y
    have eq := M.laws.ext U A fun t => (d t).trans (p t).symm
    subst U
    exact ⟨B,r.read h tx nx a b,(columnRows_iff h iw lx cx b).mp v⟩
  intro c
  constructor
  · intro n _ nw z
    obtain ⟨A,k⟩ := M.map_space n κ
    obtain ⟨B,t,v⟩ := c.base n A nw (fun a => z ((back_iff h nw).mpr a)) k
    obtain ⟨a,b,r⟩ := record_at h tx t
    exact ⟨A,a,B,b,r,(rows_iff h nw kx a).mpr k,(rows_iff h nw lx b).mpr v⟩
  intro i ix iw S sx C cx p
  have jx := x _ (M.laws.infinity.1.2 _ iw)
  have nx := x _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw))
  obtain ⟨A,k⟩ := actual_last_two M κ i S
  obtain ⟨B,t,v⟩ := c.step i S C A iw ((graphIn_iff h.trans fx sx cx).mp p) k
  obtain ⟨a,b,r⟩ := record_at h tx t
  exact ⟨_,jx,(following_iff h.trans ix jx).mpr rfl,_,nx,(following_iff h.trans jx nx).mpr rfl,
    A,a,B,b,r,(columnRows_iff h iw kx sx a).mpr k,(columnRows_iff h iw lx cx b).mpr v⟩
end IU13B1.Neeman
