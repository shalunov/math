import IU633Positions
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K X Y Z b c a x y J g : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

def fst (M : Model.{u}) (z : M.obj) := pick M.empty fun a => ∃ b, z = M.ordered a b
theorem fstOp (x y : M.obj) : fst M (M.ordered x y) = x := by
  unfold fst; apply pick_spec ⟨y,rfl⟩
  rintro _ ⟨_,he⟩
  exact (op_inj (M:=M) he).1.symm
theorem fstDef {z : Γ → M.obj} (d : V C z) : V C (fun a => fst M (z a)) := by
  unfold fst; apply V.pick (V.const _); fo

theorem swapInto (X Y : M.obj) : into M (cart M X Y) (cart M Y X) := by
  obtain ⟨f,ef,_⟩ := formEmb (X:=cart M X Y) (Y:=cart M Y X)
    ((sndDef (V.root M)).ord (fstDef (V.root M))) (by
      intro t ht
      obtain ⟨i,j,rfl,hi,hj⟩ := (cart_spec (M:=M) _ _ _).mp ht
      rw [fstOp,sndOp]
      exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,hj,hi⟩) (by
      intro t u ht hu eq
      obtain ⟨i,j,rfl,_,_⟩ := (cart_spec (M:=M) _ _ _).mp ht
      obtain ⟨p,q,rfl,_,_⟩ := (cart_spec (M:=M) _ _ _).mp hu
      simp only [fstOp,sndOp] at eq
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
      rfl)
  exact ⟨f,ef⟩

theorem prodInto {W : M.obj} (s : into M X Y) (t : into M Z W) :
    into M (cart M X Z) (cart M Y W) := by
  obtain ⟨g,eg⟩ := s
  obtain ⟨f,ef⟩ := t
  have a {i} (h : M.mem i X) := read_mem (M:=M) eg.1 h
  have b {i} (h : M.mem i Z) := read_mem (M:=M) ef.1 h
  obtain ⟨k,hk,_⟩ := formEmb (X:=cart M X Z) (Y:=cart M Y W)
    (((V.const g).rd (fstDef (V.root M))).ord ((V.const f).rd (sndDef (V.root M)))) (by
      intro v hv
      obtain ⟨i,j,rfl,hi,hj⟩ := (cart_spec (M:=M) _ _ _).mp hv
      rw [fstOp,sndOp]
      exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,(a hi).1,(b hj).1⟩) (by
      intro v u hv hu eq
      obtain ⟨i,j,rfl,hi,hj⟩ := (cart_spec (M:=M) _ _ _).mp hv
      obtain ⟨p,q,rfl,hp,hq⟩ := (cart_spec (M:=M) _ _ _).mp hu
      simp only [fstOp,sndOp] at eq
      obtain ⟨l,r⟩ := op_inj (M:=M) eq
      have u := (a hi).2
      have v := (b hj).2
      rw [l] at u; rw [r] at v
      rw [eg.2 _ _ _ u (a hp).2,ef.2 _ _ _ v (b hq).2])
  exact ⟨k,hk⟩

theorem normEq (h : M.mem x M.omega) : (asN M x).v = x := by
  have w := asN_v (M:=M) ⟨x,h⟩
  exact congrArg N.v w

theorem nn (M : Model.{u}) : into M (cart M M.omega M.omega) M.omega := by
  obtain ⟨f,ef,_⟩ := formEmb (X:=cart M M.omega M.omega) (Y:=M.omega)
    ((Num.norm (fstDef (V.root M))).cp (Num.norm (sndDef (V.root M)))).v
    (fun _ _ => N.ok _) (by
      intro v u hv hu eq
      obtain ⟨i,j,rfl,hi,hj⟩ := (cart_spec (M:=M) _ _ _).mp hv
      obtain ⟨p,q,rfl,hp,hq⟩ := (cart_spec (M:=M) _ _ _).mp hu
      simp only [fstOp,sndOp] at eq
      obtain ⟨l,r⟩ := cp_inj (N.ext eq)
      rw [← normEq hi,← normEq hj,l,r,normEq hp,normEq hq])
  exact ⟨f,ef⟩

def lexOrd (M : Model.{u}) : Rel M where
  r := (model M).lex M.mem M.mem
  defn := by
    intro Δ B x y u v
    change D B (fun t => ∃ a b c d, x t = M.ordered a b ∧ y t = M.ordered c d ∧
      (M.mem a c ∨ a = c ∧ M.mem b d))
    fo

theorem lexOrdered (h : (model M).ordinal b) :
    (lexOrd M).Ordered (cart M b M.omega) := by
  refine ⟨(model M).least_prod h.2 (omegaLimit M).1.2,?_,
    (model M).lex_asym (model M).asym (model M).asym⟩
  rintro x y z _ _ hz ⟨i,j,p,q,rfl,rfl,l⟩ ⟨a',b',c',d',e,rfl,r⟩
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
  obtain ⟨u,v,eq,hu,hv⟩ := (cart_spec (M:=M) _ _ _).mp hz
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
  refine ⟨_,_,_,_,rfl,rfl,?_⟩
  rcases l with l|⟨rfl,l⟩ <;> rcases r with r|⟨rfl,r⟩
  · exact .inl ((h.1 _ hu).2 _ r _ l)
  · exact .inl l
  · exact .inl r
  · exact .inr ⟨rfl,((omegaLimit M).1.1 _ hv).2 _ r _ l⟩

theorem lexSmall (s : M.sub a c) (zeroIn : M.mem M.empty c) (i : M.obj) :
    into M (cutSet M (cart M b M.omega) (fun z => (lexOrd M).r z (M.ordered a i)))
      (cart M c M.omega) := by
  let U := cutSet M (cart M b M.omega) (fun z => (lexOrd M).r z (M.ordered a i))
  let left (z) := if fst M z = a then M.empty else fst M z
  let tag (z) := if fst M z = a then (0 : N M) else 1
  have u : V (base M) left := V.ite ((fstDef (V.root M)).eq (V.const _))
    (V.const _) (fstDef (V.root M))
  have v : Num (base M) tag := Num.cond ((fstDef (V.root M)).eq (V.const _))
    (Num.const _) (Num.const _)
  have m {z} (hz : M.mem z U) : ∃ x y, z = M.ordered x y ∧ M.mem y M.omega ∧
      (M.mem x a ∨ x = a) := by
    obtain ⟨t,x,y,p,q,rfl,e,l⟩ := (cut_mem _ ((lexOrd M).defn (V.root M) (V.const _)) _).mp hz
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    obtain ⟨x',y',e',_,hy⟩ := (cart_spec (M:=M) _ _ _).mp t
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e'
    exact ⟨_,_,rfl,hy,l.imp_right And.left⟩
  obtain ⟨f,ef,_⟩ := formEmb (X:=U) (Y:=cart M c M.omega)
    (u.ord (v.cp (Num.norm (sndDef (V.root M)))).v) (by
      intro z hz
      refine (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,?_,N.ok _⟩
      obtain ⟨x,y,rfl,_,t⟩ := m hz
      unfold left; rw [fstOp]
      split
      · exact zeroIn
      next h => exact s _ (t.resolve_right h)) (by
      intro z w hz hw eq
      obtain ⟨x,y,rfl,hy,_⟩ := m hz
      obtain ⟨p,q,rfl,hq,_⟩ := m hw
      obtain ⟨l,r⟩ := op_inj (M:=M) eq
      obtain ⟨t,e⟩ := cp_inj (N.ext r)
      rw [sndOp,sndOp] at e
      have lh := congrArg N.v e
      rw [normEq hy,normEq hq] at lh
      subst q
      unfold left at l; unfold tag at t
      rw [fstOp,fstOp] at l t
      by_cases hx : x = a <;> by_cases hp : p = a <;>
        simp only [hx,hp,ite_true,ite_false] at l t
      · rw [hx,hp]
      · exact (nz t.symm).elim
      · exact (nz t).elim
      · rw [l])
  exact ⟨f,ef⟩

end IU633FO
