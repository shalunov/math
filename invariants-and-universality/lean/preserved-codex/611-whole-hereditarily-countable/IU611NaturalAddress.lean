import IU611FinitePairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem boxedNat (hd : M.mem d M.omega) (hb : Box M d b) (hf : Numbering M b f)
    (hx : M.mem x b) : M.mem (M.app f x) M.omega := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,hs⟩ := separate b (P:=fun i => ∃ y, M.atPair f i y ∧ ¬ M.mem y M.omega)
    (by repeat' foStep)
  have w := (hs _).mpr ⟨hx,_,hf.1.2 _ hx,no⟩
  obtain ⟨q,hq,l⟩ := hb.first (s:=s) (fun _ h => ((hs _).mp h).1)
    (fun e => z.empty_spec _ (e ▸ w))
  obtain ⟨mq,_,e,n⟩ := (hs _).mp hq
  rw [(val hf.1 e).2] at n
  obtain ⟨p,hp⟩ := separate b (P:=fun y => Prior M y q)
    (by apply L.D.prior <;> repeat' foStep)
  have finite : ∀ i, M.mem i p → M.mem (M.app f i) M.omega := by
    intro i hi
    obtain ⟨t,u⟩ := (hp _).mp hi
    exact Classical.byContradiction fun h => l _ ((hs _).mpr ⟨t,_,hf.1.2 _ t,h⟩) u
  obtain ⟨k,hk,r⟩ := boundedRows hf.1 (p:=p) (fun _ h => ((hp _).mp h).1) finite hd hd
  have sub : M.sub (M.app f q) k := by
    intro y hy
    obtain ⟨t,mt,u,rfl⟩ := (hf.2 _ mq _).mp hy
    obtain ⟨m,i,j,⟨eq,oi,oj,si,sj,_⟩,mm⟩ := (hb _).mp mt
    have im {i} (o : M.Ordinal i) (s : M.sub i m) : M.mem i d :=
      (ordinalSub o.1 (memberOrd (natOrdinal hd) mm) s).elim
        (fun e => e.symm ▸ mm) (fun e => (natOrdinal hd).1 _ mm _ e)
    exact r i j (im oi si) (im oj sj) _ _ eq ((hp _).mpr ⟨mt,u⟩) (hf.1.2 _ mt)
  exact n ((ordinalSub (hf.ord hb mq).1 (natOrdinal hk) sub).elim
    (fun e => e.symm ▸ hk) (fun g => omegaTrans M _ hk _ g))

theorem natAddress (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ t, M.mem t M.omega ∧ Encode M i j t := by
  obtain ⟨m,hm⟩ := peakExists (natOrdinal hi) (natOrdinal hj)
  have mn : M.mem m M.omega := hm.2.2.2.2.2.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)
  have hd := z.infinity.1.2 _ mn
  obtain ⟨b,hb⟩ := boxExists (natOrdinal hd)
  obtain ⟨f,hf⟩ := hb.numbering
  have hx := (hb _).mpr ⟨_,_,_,hm,succMem.mpr (.inr rfl)⟩
  exact ⟨_,boxedNat hd hb hf hx,_,rfl,_,_,_,natOrdinal hd,hb,hf,hx,hf.1.2 _ hx⟩

end IU611.Fusion
