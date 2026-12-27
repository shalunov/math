import SliceRules
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
local notation "ℕₘ" => N (face z)
variable {o : Fn (face z)} {f g r t : X}

def Witness (f g : X) (a n v w : ℕₘ) :=
  look w n = v ∧ z.ops.App f a.v (look w 0).v ∧
    ∀ i, i < n → z.ops.App g (shell a (shell i (look w i))).v (look w (S i)).v

theorem trace_word (a n v : ℕₘ) :
    z.ops.PrimTrace z.model.pairTable f g a.v n.v v.v ↔ ∃ w, Witness z f g a n v w := by
  constructor
  · rintro ⟨t,ft,last,⟨u,fu,base⟩,steps⟩
    have int : Inside (val (face z) t) := by
      apply graph_exists
      exact IU823FO.Num.val (IU823FO.V.const (M:=face z) t)
        (IU823FO.Num.norm (IU823FO.V.root _))
    let w := tab (S n) (val (face z) t)
    have atW (i : ℕₘ) (hi : i ≤ n) {b : X} (a : z.ops.App t i.v b) : (look w i).v = b := by
      let r : ℕₘ := ⟨b,(z.model.app_mem ft a).2⟩
      unfold w
      rw [look_tab int (ltS.mpr hi),val_app z ft i r a]
    refine ⟨w,N.ext (atW n (IU823FO.refl _) last),?_,?_⟩
    · exact (atW 0 (zle _) base).symm ▸ fu
    · intro i hi
      obtain ⟨b,j,k,c,tb,e1,e2,gk,tc⟩ := steps _ hi
      have bi := atW i (.inr hi) tb
      have ci := atW (S i) (Sle.mpr hi) tc
      have ej : j = (shell i (look w i)).v := z.model.enc_val e1
        (show z.ops.Enc z.model.pairTable i.v b (shell i (look w i)).v from bi ▸ shell_enc z i (look w i))
      have ek : k = (shell a (shell i (look w i))).v := z.model.enc_val e2
        (show z.ops.Enc z.model.pairTable a.v j (shell a (shell i (look w i))).v from
          ej.symm ▸ shell_enc z a (shell i (look w i)))
      exact ci.symm ▸ ek ▸ gk
  · rintro ⟨w,e,b,steps⟩
    have int : Inside (fun i : ℕₘ => look w i) := by
      apply graph_exists
      exact IU823FO.Num.look (.const w) (IU823FO.Num.norm (IU823FO.V.root _))
    obtain ⟨r,gr⟩ := int
    obtain ⟨t,p,ft⟩ := z.model.pref_exists (S n).ok (graph_fun z gr)
    have tw (i : ℕₘ) (hi : i ≤ n) : z.ops.App t i.v (look w i).v :=
      (p _).mpr ⟨i.v,_,ltS.mpr hi,(graph_app z gr i _).mpr rfl,rfl⟩
    refine ⟨t,ft,e ▸ tw n (IU823FO.refl _),⟨_,b,tw 0 (zle _)⟩,?_⟩
    intro i hi
    let j : ℕₘ := ⟨i,(z.model.nat_props n.ok).1 _ hi⟩
    exact ⟨_,_,_,_,tw j (.inr hi),shell_enc z j _,shell_enc z a _,steps j hi,
      tw (S j) (Sle.mpr hi)⟩

theorem enum_prim (hf : EnumGraph o f) (hg : EnumGraph o g)
    (e : ∀ i v, z.ops.App t i v ↔ ∃ a n, z.ops.Enc z.model.pairTable a n i ∧
       z.ops.PrimTrace z.model.pairTable f g a n v) : EnumGraph o t := by
  apply enumerate z (fun i v => ∃ a n w, i = shell a n ∧ Witness z f g a n v w)
  · intro i v
    refine (e i.v v.v).trans ?_
    constructor
    · rintro ⟨a,n,en,tr⟩
      obtain ⟨ha,hn,_⟩ := (z.model.pairTable_spec _ _ _).mp en
      let x : ℕₘ := ⟨a,ha⟩
      let y : ℕₘ := ⟨n,hn⟩
      obtain ⟨w,c⟩ := (trace_word z x y v).mp tr
      exact ⟨x,y,w,N.ext (z.model.enc_val en (shell_enc z x y)),c⟩
    · rintro ⟨a,n,w,rfl,c⟩
      exact ⟨_,_,shell_enc z _ _,(trace_word z a n v).mpr ⟨w,c⟩⟩
  · unfold Witness
    compile_test
end
end IU872.ZF.To823
