import IU13BMountBinary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {κ Λ Q L f g S C B : M.obj}

def PairSet (M : ZFCModel.{0}) (κ S : M.obj) :=
  ∀ z, M.mem z S → ∃ i j, M.mem i κ ∧ M.mem j κ ∧ z = M.ordered i j

theorem PairSet.args (s : PairSet M κ S) (a : M.atPair S i j) : M.mem i κ ∧ M.mem j κ := by
  obtain ⟨_,_,u,v,eq⟩ := s _ a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact ⟨u,v⟩

theorem AgreeOn.square (z : AgreeOn M X Q κ L) (kl : M.sub κ L)
    (s : PairSet M κ S) : M.mem S X ↔ M.mem S Q :=
  z S (by
    intro v vs
    obtain ⟨i,j,a,b,c⟩ := s v vs
    exact ⟨i,j,a,kl _ b,c⟩)

theorem AgreeOn.unary (z : AgreeOn M X Q κ L) (kl : M.sub κ L)
    (h : Local M Q) (x : Local M X) (k : M.mem κ X) (d : M.mem D Q)
    (s : M.sub D κ) : M.mem D X := by
  obtain ⟨f,fq,m,_⟩ := h.identity d
  have fx := (z.square kl (S := f) (by
    intro t a
    obtain ⟨i,di,rfl⟩ := m.1 _ a
    exact ⟨_,_,s _ di,s _ (m.2 i di).1,rfl⟩)).mpr fq
  obtain ⟨U,ux,r⟩ := x.domains _ k _ k _ fx
  have eq : U = D := by
    apply M.laws.ext
    intro i
    rw [r]
    exact ⟨fun ⟨_,_,_,e⟩ => (pair_domain m e).1,fun a => ⟨s _ a,_,s _ (m.2 _ a).1,(m.2 _ a).2⟩⟩
  exact eq ▸ ux

/-- Actual two domain sets in the issuer. No reference to the
predecessor's functions, atomic tests, or their truth. -/
structure TwoStocks (M : ZFCModel.{0}) (X κ Λ E F : M.obj) : Prop where
  unary : ∃ U V, M.Map E U V ∧ ∀ d, M.mem d U ↔ M.mem d X ∧ M.sub d κ
  binary : ∃ W Z, M.Map F W Z ∧ (∀ d, M.mem d W ↔ M.mem d X ∧ PairSet M κ d) ∧
    ∀ y, M.mem y Z → PairSet M Λ y

theorem TwoStocks.hit (t : TwoStocks M X κ Λ E F) (q : Local M Q) (k : M.mem κ Q)
    (z : AgreeOn M X Q κ L) (kl : M.sub κ L)
    (u : M.mem f Q) (v : M.mem g Q) {b : Bool} (test : ShortBinaryTest M f g S b)
    (p : PairSet M κ S) : ∃ C, M.atPair F S C := by
  obtain ⟨W,Z,m,w,_⟩ := t.binary
  have a := q.binary k u v test (fun _ _ => p.args)
  exact ⟨_,(m.2 _ ((w _).mpr ⟨(z.square kl p).mpr a,p⟩)).2⟩

theorem TwoStocks.domain (t : TwoStocks M X κ Λ E F) (q : Local M Q) (k : M.mem κ Q)
    (z : AgreeOn M X Q κ L) (kl : M.sub κ L) : TestDomain M Q κ F := by
  intro f g D J u v r s b S test
  apply t.hit q k z kl u v test
  intro a m
  obtain ⟨i,j,_,_,p,l,e,_⟩ := (test _).mp m
  exact ⟨i,j,r.1 _ (pair_domain r.2.map p).1,s.1 _ (pair_domain s.2.map l).1,e⟩
end IU13B1.Neeman
