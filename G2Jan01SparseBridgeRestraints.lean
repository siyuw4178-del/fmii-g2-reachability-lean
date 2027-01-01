import G2Jan01SparseBridgeCore

namespace ILR.G2Jan01.Sparse

structure BridgeSafe (G : Graph n) (D : BridgeData n k pad) : Prop where
  injective : Function.Injective D.port
  noBlueIn : ∀ i v, G.blue v (D.port i)=false
  noBlueOut : ∀ i v, G.blue (D.port i) v=false
  noRedFromExit : ∀ v, G.red D.clockExit v=false
  noBlueIntoExit : ∀ v, G.blue v D.clockExit=false
  exitNotPort : ∀ i, D.port i≠D.clockExit

theorem bridge_restrained (G : Graph n) (D : BridgeData n k pad)
    (old : Restrained G) (safe : BridgeSafe G D) : Restrained (bridgeGraph G D) := by
  classical
  obtain ⟨ro,ri,bo,bi,nof⟩ := old
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w he hf
    rcases fin_join_cases u with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
      rcases fin_join_cases w with ⟨c,rfl⟩|⟨c,rfl⟩ <;> simp [extraRed] at he hf
    · rw [ro a b c he hf]
    · obtain ⟨e,_⟩ := hf
      subst a
      simp [safe.noRedFromExit] at he
    · obtain ⟨e,_⟩ := he
      subst a
      simp [safe.noRedFromExit] at hf
    · have : b=c := Fin.ext (by omega)
      rw [this]
    · have : b=c := Fin.ext (by omega)
      rw [this]
  · intro v u w he hf
    rcases fin_join_cases v with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases u with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
      rcases fin_join_cases w with ⟨c,rfl⟩|⟨c,rfl⟩ <;> simp [extraRed] at he hf
    · rw [ri a b c he hf]
    · rw [he.1,hf.1]
    · omega
    · omega
    · have : b=c := Fin.ext (by omega)
      rw [this]
  · intro u v w he hf
    rcases fin_join_cases u with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
      rcases fin_join_cases w with ⟨c,rfl⟩|⟨c,rfl⟩ <;> simp [extraBlue,toPort_iff] at he hf
    · rw [bo a b c he hf]
    · obtain ⟨i,hi,ei⟩ := he
      obtain ⟨j,hj,ej⟩ := hf
      have eq : i=j := Fin.ext (by omega)
      rw [←ei,←ej,eq]
    · obtain ⟨i,hi,_⟩ := he
      omega
    · obtain ⟨i,hi,_⟩ := hf
      omega
    · have : b=c := Fin.ext (by omega)
      rw [this]
  · intro v u w he hf
    rcases fin_join_cases v with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases u with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
      rcases fin_join_cases w with ⟨c,rfl⟩|⟨c,rfl⟩ <;> simp [extraBlue,toPort_iff] at he hf
    · rw [bi a b c he hf]
    · obtain ⟨i,_,e⟩ := hf
      subst a
      simp [safe.noBlueIn] at he
    · obtain ⟨i,_,e⟩ := he
      subst a
      simp [safe.noBlueIn] at hf
    · obtain ⟨i,hi,ei⟩ := he
      obtain ⟨j,hj,ej⟩ := hf
      have eq := safe.injective (ei.trans ej.symm)
      have : b=c := Fin.ext (by omega)
      rw [this]
    · have : b=c := Fin.ext (by omega)
      rw [this]
  · intro v iR iB oR oB er eb fr fb
    rcases fin_join_cases v with ⟨a,rfl⟩|⟨a,rfl⟩
    · rcases fin_join_cases iR with ⟨b,rfl⟩|⟨b,rfl⟩ <;> simp at er
      rcases fin_join_cases oB with ⟨e,rfl⟩|⟨e,rfl⟩ <;> simp at fb
      rcases fin_join_cases iB with ⟨c,rfl⟩|⟨c,rfl⟩
      · simp at eb
        rcases fin_join_cases oR with ⟨d,rfl⟩|⟨d,rfl⟩
        · simp at fr
          exact nof a b c d e er eb fr fb
        · simp at fr
          obtain ⟨eq,_⟩ := fr
          subst a
          simp [safe.noBlueIntoExit] at eb
      · simp [toPort_iff] at eb
        obtain ⟨i,_,eq⟩ := eb
        subst a
        simp [safe.noBlueOut] at fb
    · rcases fin_join_cases iB with ⟨c,rfl⟩|⟨c,rfl⟩ <;> simp [extraBlue] at eb
      rcases fin_join_cases oR with ⟨d,rfl⟩|⟨d,rfl⟩ <;> simp [extraRed] at fr
      omega

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.bridge_restrained

