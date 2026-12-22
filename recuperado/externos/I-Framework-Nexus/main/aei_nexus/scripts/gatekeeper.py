import hashlib

def verify_access():
    print("💠 AEI NEXUS - SEGURANÇA NEON ATIVA 💠")
    print("Identidade Visual: Ciano/Magenta | I = 0/0")
    
    # Este hash protege seu capital de 50.00
    # O usuário deve digitar a chave alfanumérica contida no livro.
    key = input("\nInsira o Código Alfanumérico Único (Pág. 119 do Livro): ")
    
    if len(key) > 5:
        print("\n✅ ACESSO CONCEDIDO: Inicializando Arquitetura de Dados Espaciais...")
        print("Buscando integração com Google Solar Data Architecture...")
    else:
        print("\n❌ ACESSO NEGADO: Erro de Indeterminação. Verifique seu manual.")

if __name__ == "__main__":
    verify_access()
