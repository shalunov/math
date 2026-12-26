import IU892Upper
import IU892DPowerProduct
import IU892DUnaryRaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f g a b e k x y z s H i j n m t : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

def Emb (a b : X) := ∃ f, MapTo f a b ∧ InjectiveOn f

theorem emb_of_sub (Z : ZF X) (h : Sub a b) : Emb a b := by
  obtain ⟨f,hf,t⟩ := Z.makeMap a b (fun v => v sndV = v fstV) (D.eq _ _)
    (fun x hx => ⟨x,⟨h _ hx,rfl⟩,fun _ r => r.2⟩)
  change ∀ i v, Get f i v → v = i at t
  exact ⟨f,hf,fun _ _ _ r s => (t _ _ r).symm.trans (t _ _ s)⟩

theorem emb_back (Z : ZF X) (h : CardAs a b) : Emb b a := by
  obtain ⟨f,hf,inj,onto⟩ := h
  obtain ⟨g,hg,t⟩ := Z.makeMap b a (fun v => Get (v (par f)) (v sndV) (v fstV))
    (by apply D.Get) (by
      intro x hx
      obtain ⟨i,r⟩ := onto x hx
      exact ⟨i,⟨hf.1.domain r,r⟩,fun _ s => inj _ _ _ s.2 r⟩)
  change ∀ x i, Get g x i → Get f i x at t
  exact ⟨g,hg,fun _ _ _ r s => hf.single (t _ _ r) (t _ _ s)⟩

theorem compose (Z : ZF X) (hf : MapTo f a b) (fi : InjectiveOn f)
    (hg : MapTo g b c) (gi : InjectiveOn g) :
    ∃ h, MapTo h a c ∧ InjectiveOn h ∧ ∀ i j, Get h i j → ∃ x, Get f i x ∧ Get g x j := by
  obtain ⟨h,r,t⟩ := Z.makeMap a c (fun v => ∃ x, Get (v (par f)) (v fstV) x ∧
      Get (v (par g)) x (v sndV)) (by apply D.ex; apply D.conj; apply D.Get; apply D.Get) (by
    intro i hi
    obtain ⟨x,l⟩ := hf.total hi
    obtain ⟨j,q⟩ := hg.total (hf.range l)
    refine ⟨j,⟨hg.range q,x,l,q⟩,?_⟩
    rintro j' ⟨_,y,k,u⟩
    obtain rfl := hf.single k l
    exact hg.single u q)
  change ∀ i j, Get h i j → ∃ x, Get f i x ∧ Get g x j at t
  refine ⟨h,r,?_,t⟩
  intro i j z p q
  obtain ⟨x,l,m⟩ := t _ _ p
  obtain ⟨y,u,v⟩ := t _ _ q
  obtain rfl := gi _ _ _ m v
  exact fi _ _ _ l u

theorem Emb.trans (Z : ZF X) (h : Emb a b) (g : Emb b c) : Emb a c := by
  obtain ⟨_,r,i⟩ := h
  obtain ⟨_,s,j⟩ := g
  obtain ⟨t,m,k,_⟩ := compose Z r i s j
  exact ⟨t,m,k⟩

theorem source_smaller (Z : ZF X) (h : Emb a b) (g : Smaller b c) : Smaller a c := by
  obtain ⟨_,r,i⟩ := h
  obtain ⟨_,s,j,y,hy,l⟩ := g
  obtain ⟨t,m,k,e⟩ := compose Z r i s j
  refine ⟨t,m,k,y,hy,fun x z => ?_⟩
  obtain ⟨v,_,p⟩ := e _ _ z
  exact l v p

theorem forward (h : CardAs a b) : Emb a b := by
  obtain ⟨t,m,k,_⟩ := h
  exact ⟨t,m,k⟩

include Z hw in
theorem emb_nat (iw : i ∈ₘ w) (jw : j ∈ₘ w) (e : Emb i j) :
    (⟨i,iw⟩ : IU823FO.N B) ≤ ⟨j,jw⟩ := by
  obtain ⟨f,hf,inj⟩ := e
  let a : IU823FO.N B := ⟨i,iw⟩
  have ev (n : IU823FO.N B) (l : n < a) :
      Get f n.v (IU823FO.val B f n).v := by
    obtain ⟨x,t⟩ := hf.total (show n.v ∈ₘ i from l)
    let k : IU823FO.N B := ⟨x,hw.closed Z jw x (hf.range t)⟩
    have eq : IU823FO.val B f n = k := by
      unfold IU823FO.val
      rw [read_get Z hw hf t]
      exact IU823FO.asN_v k
    rw [eq]
    exact t
  apply IU821FO.no_crowd (M:=B) _ _ f
  · exact fun n h => hf.range (ev n h)
  · intro u v p q t
    have r := ev u p
    rw [t] at r
    exact IU823FO.N.ext (inj _ _ _ r (ev v q))

include Z hw in
theorem no_smaller (nw : n ∈ₘ w) (na : CardAs n a) (h : Emb b a) : ¬ Smaller a b := by
  intro m
  obtain ⟨_,r,i⟩ := h.trans Z (emb_back Z na)
  obtain ⟨f,t,u,y,yn,miss⟩ := (source_smaller Z (forward na) m).target_injection Z r i
  obtain ⟨s,hs⟩ := Z.succ n
  obtain ⟨g,hg⟩ := Pairing.extend Z f n y
  have gg := Pairing.extend_map Z t yn hs hg
  have get {a b} (e : Get g a b) : Get f a b ∨ a = n ∧ b = y := by
    obtain ⟨p,op,l⟩ := e
    exact ((hg p).mp l).imp (fun v => ⟨p,op,v⟩) op.inj
  have inj : InjectiveOn g := by
    intro x z j k l
    rcases get k with a|⟨rfl,r1⟩ <;> rcases get l with b|⟨rfl,r2⟩
    · exact u _ _ _ a b
    · exact (miss _ (r2 ▸ a)).elim
    · exact (miss _ (r1 ▸ b)).elim
    · rfl
  exact IU823FO.nlt (emb_nat Z hw (hw.1.2 _ _ nw hs) nw ⟨g,gg,inj⟩) (BM.succ_hit hs)

include Z hw in
theorem reverse_emb (iw : i ∈ₘ w) (jw : j ∈ₘ w)
    (ia : CardAs i a) (jb : CardAs j b) (h : ¬ Smaller a b) : Emb b a := by
  rcases hw.trichotomy Z iw jw with l|l|l
  · obtain ⟨f,hf,g⟩ := Z.makeMap i j (fun v => v sndV = v fstV) (D.eq _ _)
      (fun x hx => ⟨x,⟨hw.transitive Z jw _ l _ hx,rfl⟩,fun _ t => t.2⟩)
    change ∀ x y, Get f x y → y = x at g
    have m : Smaller i j := ⟨f,hf,fun _ _ _ u v => (g _ _ u).symm.trans (g _ _ v),i,l,
      fun x r => Z.irrefl i ((g _ _ r).symm ▸ hf.1.domain r)⟩
    obtain ⟨_,t,u⟩ := forward jb
    exact (h ((source_smaller Z (emb_back Z ia) m).target_injection Z t u)).elim
  · subst j
    exact (emb_back Z jb).trans Z (forward ia)
  · exact ((emb_back Z jb).trans Z (emb_of_sub Z (hw.transitive Z iw _ l))).trans Z (forward ia)

#print axioms reverse_emb
#print axioms no_smaller
end IU892Transfer
